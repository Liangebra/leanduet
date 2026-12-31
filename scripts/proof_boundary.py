"""Occurrence cuts on trusted outputs of proof_dependencies.project.

This checks incidence only. A rule checker must separately certify the
conclusion, carried terms, contexts and the ordered role conversion.
"""
from collections import defaultdict


def inspect_cut(projection, output, interior):
    """Classify deletion of interior with one surviving output.

    Port positions are local to the supplied snapshot. Return every crossing,
    including repeated occurrences. Never use rendered propositions as keys.
    """
    if (projection.get('status') != 'projected' or
            projection.get('profile') != 'proof-ports-v1'):
        return {'decision': 'unresolved'}
    rows = projection['events']
    events = {row['id']: row for row in rows}
    erased = set(interior)
    region = erased | {output}
    if (len(events) != len(rows) or output in erased or not region <= events.keys()
            or projection['root'] in erased):
        raise ValueError('Invalid cut or event identity')
    upstream = defaultdict(list)
    incoming, escaping, retained = [], [], []
    for consumer, row in events.items():
        for position, port in enumerate(row['inputs']):
            if port.get('status') != 'present':
                return {'decision': 'unresolved'}
            producer = port['producer']
            edge = dict(port, consumer=consumer, position=position)
            if consumer in region:
                if producer in region:
                    upstream[consumer].append(producer)
                else:
                    incoming.append(edge)
            elif producer in erased:
                escaping.append(edge)
            elif producer == output:
                retained.append(edge)
    seen, todo = set(), [output]
    while todo:
        key = todo.pop()
        if key not in seen:
            seen.add(key)
            todo.extend(upstream[key])
    if seen != region:
        raise ValueError('Interior must feed output within the cut')
    return {'decision': 'escape' if escaping else 'closed',
            'incoming': incoming, 'escaping': escaping, 'retained': retained}
