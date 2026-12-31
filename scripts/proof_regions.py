"""Read-only incidence diagnostics on trusted proof-ports-v1 projections.

No type checking, site inference or permission to rewrite is implied.
"""
from collections import defaultdict
from graphlib import TopologicalSorter


def partition(sites):
    """Return blocks of aligned site keys. Keys can include tagged anchors."""
    groups = defaultdict(set)
    for site, producer in sites.items():
        if producer is None:
            raise ValueError('Unknown producer')
        groups[producer].add(site)
    return frozenset(frozenset(block) for block in groups.values())


def compare_sites(left, right, *, required, anchors=None):
    """Check a global partial bijection on the observed support.

    Sites are caller-aligned (including roles and occurrence indices).
    anchors maps fixed labels to pairs of producer IDs. Include unused
    fixed identities too, so they cannot be captured by a free identity.
    """
    required = set(required)
    if left.keys() != required or right.keys() != required:
        return {'decision': 'unresolved'}
    pairs = [(('anchor', k), a, b) for k, (a, b) in (anchors or {}).items()]
    pairs.extend((('use', k), x, right[k]) for k, x in left.items())
    if any(x is None or y is None for _, x, y in pairs):
        return {'decision': 'unresolved'}
    forward, backward, first_left, first_right = {}, {}, {}, {}
    conflicts = {}
    for site, x, y in pairs:
        if forward.setdefault(x, y) != y:
            conflicts.setdefault('split', (first_left[x], site))
        if backward.setdefault(y, x) != x:
            conflicts.setdefault('merge', (first_right[y], site))
        first_left.setdefault(x, site)
        first_right.setdefault(y, site)
    if conflicts:
        return {'decision': 'different', 'witnesses': conflicts}
    return {'decision': 'same', 'mapping': forward}


def _reachable(seeds, links, allowed):
    seen, todo = set(), list(seeds)
    while todo:
        k = todo.pop()
        if k in allowed and k not in seen:
            seen.add(k)
            todo.extend(links.get(k, ()))
    return seen


def inspect_region(graph, outputs, interior):
    """Check exterior incidence and acyclicity of a single-vertex quotient.

    outputs and interior are disjoint sets of event IDs. Multiple labelled
    outputs can refer to the same event: retain that site map separately.
    Local binding sources are terminals; this check covers proof edges only.
    """
    if graph.get('status') != 'projected' or graph.get('profile') != 'proof-ports-v1':
        return {'decision': 'unresolved'}
    rows = graph['events']
    events = {e['id']: e for e in rows}
    kept, erased = set(outputs), set(interior)
    region = kept | erased
    if (not kept or kept & erased or len(events) != len(rows)
            or not region <= events.keys() or graph['root'] in erased):
        raise ValueError('Invalid region or event identity')
    buckets = {key: [] for key in ('incoming', 'internal', 'retained', 'escaping')}
    prev, nxt = defaultdict(set), defaultdict(set)
    for c, event in events.items():
        for pos, port in enumerate(event['inputs']):
            if port.get('status') != 'present' or not port.get('producer'):
                return {'decision': 'unresolved'}
            p = port['producer']
            if p in events:
                prev[c].add(p)
                nxt[p].add(c)
            elif p not in event['scope']:
                return {'decision': 'unresolved'}
            if c in region:
                key = 'internal' if p in region else 'incoming'
            elif p in region:
                key = 'retained' if p in kept else 'escaping'
            else:
                continue
            buckets[key].append(dict(port, consumer=c, position=pos))
    TopologicalSorter(prev).prepare()
    if _reachable(kept, prev, region) != region:
        raise ValueError('Interior must feed an output inside the region')
    for edges in buckets.values():
        edges.sort(key=lambda e: (e['consumer'], e['position']))
    outside = events.keys() - region
    starts = {e['consumer'] for key in ('escaping', 'retained') for e in buckets[key]}
    ends = {e['producer'] for e in buckets['incoming']}
    returns = _reachable(starts, nxt, outside) & ends
    return dict(buckets, decision='escape' if buckets['escaping'] else 'closed',
                quotientAcyclic=not returns, returnProducers=sorted(returns))
