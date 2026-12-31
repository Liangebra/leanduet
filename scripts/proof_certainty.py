"""Read-only claims supported across a complete family of joint correspondences."""


def _atoms(values):
    if not isinstance(values, (list, tuple, set, frozenset)):
        raise ValueError('Expected a finite collection of claim IDs')
    if any(not isinstance(x, str) or not x.strip() for x in values):
        raise ValueError('Expected nonempty string claim IDs')
    return frozenset(values)


def _closure(facts, rules):
    # A synchronous round either stops or adds at least one new rule head.
    for _ in range(len(rules)):
        more = {head for body, head in rules if body <= facts}
        if more <= facts:
            break
        facts = facts | more
    return facts


def proof_certainty(rows, rules, *, complete=False):
    """Classify all IDs mentioned in rows or positive Horn rules.

    Each row gives the facts of ONE entire alignment. A rule is a pair
    (premises, head). Alternative rules may justify the same head.
    Caller is responsible for admissibility, coverage and rule validity.
    Witnesses are zero-based row indices, relative to the supplied order.
    """
    if complete is not True or rows is None or rules is None:
        return {'decision': 'unresolved'}
    if not isinstance(rows, (list, tuple)) or not isinstance(rules, (list, tuple)):
        raise ValueError('Expected ordered lists of rows and rules')
    if any(row is None for row in rows):
        return {'decision': 'unresolved'}
    if not rows:
        return {'decision': 'conflict'}

    worlds = [_atoms(row) for row in rows]
    vocabulary = set().union(*worlds)
    program = []
    for rule in rules:
        if not isinstance(rule, (tuple, list)) or len(rule) != 2:
            raise ValueError('Expected (premises, head)')
        body, head = rule
        body = _atoms(body)
        vocabulary.update(body)
        vocabulary.update(_atoms([head]))
        program.append((body, head))

    closures = [_closure(row, program) for row in worlds]
    certain = []
    contingent = {}
    unsupported = []
    for atom in sorted(vocabulary):
        yes = next((i for i, row in enumerate(closures) if atom in row), None)
        no = next((i for i, row in enumerate(closures) if atom not in row), None)
        if no is None:
            certain.append(atom)
        elif yes is None:
            unsupported.append(atom)
        else:
            contingent[atom] = {'supported': yes, 'unsupported': no}
    return {'decision': 'classified', 'certain': certain,
            'contingent': contingent, 'unsupported': unsupported}
