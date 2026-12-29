"""Read-only reference diagnostics between trusted proof-ports-v1 snapshots.

The caller supplies the candidate relation. No type checking, semantic
identity inference or permission to rewrite is implied.
"""
from collections import defaultdict, deque


def _ports(graph):
    if graph.get('status') != 'projected' or graph.get('profile') != 'proof-ports-v1':
        return None
    rows = graph['events']
    events = {row['id'] for row in rows}
    if len(events) != len(rows):
        raise ValueError('Duplicate event')
    ports = {}
    for row in rows:
        for pos, port in enumerate(row['inputs']):
            producer = port.get('producer')
            if (port.get('status') != 'present' or not producer or not port.get('evidence')
                    or (producer not in events and producer not in row['scope'])):
                return None
            ports[row['id'], pos] = producer
    return ports


def _known(site, ports):
    return (isinstance(site, tuple) and len(site) == 2
            and type(site[1]) is int and site in ports)


def _match(options):
    """Find an injection covering the left side by augmenting paths."""
    chosen, owner = {}, {}
    for start in options:
        queue, via = deque([start]), {}
        free = None
        while queue and free is None:
            left = queue.popleft()
            for right in options[left]:
                if right in via:
                    continue
                via[right] = left
                if right not in owner:
                    free = right
                    break
                queue.append(owner[right])
        if free is None:
            return None
        while free is not None:
            left = via[free]
            owner[free] = left
            chosen[left], free = free, chosen.get(left)
    return chosen


def _alignment(old, new, candidates):
    # All uses of a producer must travel together, to distinct ports.
    groups = defaultdict(list)
    for site in candidates:
        groups[old[site]].append(site)
    options = {}
    for producer, sites in groups.items():
        targets = defaultdict(lambda: defaultdict(list))
        for site in sites:
            for port in candidates[site]:
                targets[new[port]][site].append(port)
        options[producer] = {}
        for target, rows in targets.items():
            if len(rows) == len(sites):
                assignment = _match(rows)
                if assignment is not None:
                    options[producer][target] = assignment

    # Distinct producers must stay distinct. Their chosen port sets are
    # disjoint because each target port has exactly one producer.
    mapping = _match(options)
    if mapping is None:
        return None
    return {site: port for p, q in mapping.items() for site, port in options[p][q].items()}


def trace_reference(before, after, *, required, candidates, focus, complete=False):
    """Classify one old direct use across all sharing-preserving alignments.

    Sites are (consumer ID, input list position) within their own snapshot.
    Supply all required old sites and their complete, independently checked
    target options. An explicit empty domain rules out an alignment. Missing
    information leaves it unresolved. Witness maps retain both addresses.
    """
    required = set(required)
    unresolved = {'decision': 'unresolved'}
    if complete is not True or focus not in required or candidates.keys() != required:
        return unresolved
    old, new = _ports(before), _ports(after)
    if old is None or new is None or not _known(focus, old):
        return unresolved
    if not all(_known(s, old) for s in required):
        return unresolved
    domains = {}
    for site, choices in candidates.items():
        if not _known(site, old) or choices is None:
            return unresolved
        domains[site] = tuple(choices)
        if not all(_known(p, new) for p in domains[site]):
            return unresolved

    first = _alignment(old, new, domains)
    if first is None:
        return {'decision': 'conflict'}
    target = first[focus]
    producer = new[target]
    choices = domains[focus]
    domains[focus] = [p for p in choices if new[p] != producer]
    alternate = _alignment(old, new, domains)
    if alternate is not None:
        return {'decision': 'ambiguous', 'witnesses': [first, alternate]}

    domains[focus] = [p for p in choices if p != target]
    alternate = _alignment(old, new, domains)
    if alternate is not None:
        return {'decision': 'producer_only', 'producer': producer,
                'witnesses': [first, alternate]}
    return {'decision': 'unique_port', 'producer': producer, 'port': target,
            'witnesses': [first]}
