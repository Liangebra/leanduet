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


def _validated_domains(before, after, required, candidates, complete):
    required = set(required)
    if complete is not True or candidates.keys() != required:
        return None
    old, new = _ports(before), _ports(after)
    if old is None or new is None or not all(_known(s, old) for s in required):
        return None
    domains = {}
    for site, choices in candidates.items():
        if choices is None:
            return None
        domains[site] = tuple(choices)
        if not all(_known(p, new) for p in domains[site]):
            return None
    return old, new, domains


def enumerate_alignments(before, after, *, required, candidates, complete=False,
                         max_checks=10000):
    """Enumerate the entire finite family under the same sharing policy.

    The supplied candidate domains must already be exhaustive and checked.
    Each bounded feasibility check uses the existing joint matcher.
    If the budget is exhausted, expose no partial family as complete.
    An empty complete family means conflict; one empty mapping is a world.
    """
    if type(max_checks) is not int or max_checks < 1:
        raise ValueError('Expected a positive integer feasibility budget')
    validated = _validated_domains(before, after, required, candidates, complete)
    if validated is None:
        return {'decision': 'unresolved'}
    old, new, domains = validated
    domains = {s: tuple(dict.fromkeys(ports)) for s, ports in domains.items()}
    sites = sorted(domains, key=lambda s: len(domains[s]))
    working = dict(domains)
    checks = 1
    first = _alignment(old, new, working)
    if first is None:
        return {'decision': 'enumerated', 'complete': True, 'alignments': []}
    if not sites:
        return {'decision': 'enumerated', 'complete': True, 'alignments': [first]}

    rows = []
    stack = [iter(domains[sites[0]])]
    while stack:
        i = len(stack) - 1
        site = sites[i]
        try:
            port = next(stack[-1])
        except StopIteration:
            working[site] = domains[site]
            stack.pop()
            continue
        if checks >= max_checks:
            return {'decision': 'unresolved', 'reason': 'budget'}
        working[site] = (port,)
        checks += 1
        witness = _alignment(old, new, working)
        if witness is None:
            continue
        if i + 1 == len(sites):
            rows.append(witness)
        else:
            stack.append(iter(domains[sites[i + 1]]))
    return {'decision': 'enumerated', 'complete': True, 'alignments': rows}


def trace_reference(before, after, *, required, candidates, focus, complete=False):
    """Classify one old direct use across all sharing-preserving alignments.

    Sites are (consumer ID, input list position) within their own snapshot.
    Supply all required old sites and their complete, independently checked
    target options. An explicit empty domain rules out an alignment. Missing
    information leaves it unresolved. Witness maps retain both addresses.
    """
    required = set(required)
    if focus not in required:
        return {'decision': 'unresolved'}
    validated = _validated_domains(before, after, required, candidates, complete)
    if validated is None:
        return {'decision': 'unresolved'}
    old, new, domains = validated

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


def exact_path_domains(before, after, *, kernel_alpha_equal=False):
    """Complete singleton domains for an explicitly restricted transport policy.

    A caller must independently establish alpha-equivalence of the actual
    proof expressions, not just definitional equality of their statements.
    This is a conditional diagnostic on trusted proof-ports-v1 projections,
    not an alpha-equivalence checker. It deliberately rejects changed paths,
    changed sharing, missing ports and incomplete or differently scoped
    projections. Source ranges and display names are not transport evidence.

    None means unresolved; an empty dict is a valid zero-port domain.
    """
    if kernel_alpha_equal is not True:
        return None
    try:
        old, new = _ports(before), _ports(after)
        if old is None or new is None or old != new:
            return None
        # Raw occurrence identifiers are snapshot-local. They may be used as
        # addresses only under the stated exact-path policy and external audit.
        graph_fields = ('root', 'body', 'interface', 'witnesses',
                        'definitionsWithoutReachableProofPort')
        if any(before[k] != after[k] for k in graph_fields):
            return None
        def signature(graph):
            return {
                e['id']: (
                    e['kind'], e['scope'], e['reference'], e['introduces'],
                    e['evidence'], e['freeProofInputs'], e['directOffered'],
                    tuple((p['role'], p['index'], p['producer'], p['evidence'],
                           p['status']) for p in e['inputs'])
                )
                for e in graph['events']
            }
        if signature(before) != signature(after):
            return None
    except (KeyError, TypeError, ValueError):
        return None
    return {site: (site,) for site in old}
