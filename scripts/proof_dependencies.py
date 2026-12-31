"""Read-only projection of native-occurrences-v1/v2. No claim of a mathematical quotient."""
import argparse
import json
from pathlib import Path


def keyed(rows):
    index = {r['id']: r for r in rows}
    if len(index) != len(rows):
        raise ValueError('Duplicate identity')
    return index


def identifier_index(evidence, events):
    """Index observed tokens, never infer a proof event from a single hit."""
    by_head = {}
    for event_id, event in events.items():
        if event['reference']:
            by_head.setdefault(event['reference'], []).append(event_id)
    decl = evidence['declaration']
    offset = decl['sourceRange']['startByte']
    raw = decl['source'].encode('utf-8')
    if offset + len(raw) != decl['sourceRange']['endByte']:
        raise ValueError('Wrong declaration byte length')
    tokens = {}
    seen = set()
    for key, token in evidence.items():
        if not key.startswith('identifier:'):
            continue
        span = token['sourceRange']
        a, b = span['startByte'] - offset, span['endByte'] - offset
        if (not 0 <= a < b <= len(raw) or (a, b) in seen
                or raw[a:b].decode('utf-8') != token['spelling']):
            raise ValueError('Invalid or duplicate identifier range')
        seen.add((a, b))
        heads = token['heads']
        matches = [k for head in heads for k in by_head.get(head, [])]
        tokens[key] = {'sourceRange': span, 'spelling': token['spelling'], 'heads': heads,
                       'candidateEvents': matches, 'alignment': 'unknown'}
    return tokens


def project(context):
    """Follow actual local proof definitions, retaining raw paths as witnesses."""
    if context['coverage'].get('projectionFailure') or context['proofStatus'].startswith('contains_'):
        return {'status': 'unresolved', 'reason': 'projection unavailable or incomplete proof'}
    evidence = keyed(context['evidence'])
    terms = {k: v for k, v in evidence.items() if k.startswith('term:')}
    bindings = keyed(context['bindings'])
    if 'term:proof' not in terms or any(n.get('opaque') or n.get('truncated') or
                                        n.get('omittedProofArguments') for n in terms.values()):
        return {'status': 'unresolved', 'reason': 'missing, opaque or clipped proof term'}
    sources = [r for k, r in evidence.items() if k.startswith('source:')]
    blocks = {}
    for obs in sources:
        if not obs['blockId'] or not obs['sourceRange'] or obs.get('opaque'):
            continue
        block = blocks.setdefault(obs['blockId'], {'range': obs['sourceRange'],
                                  'observations': [], 'candidateEvents': []})
        if block['range'] != obs['sourceRange']:
            raise ValueError('Contradictory block ranges')
        block['observations'].append(obs['id'])

    def child(n, role, index=None):
        matches = [p['producer'] for p in n['inputs'] if (p['role'], p['index']) == (role, index)]
        if len(matches) != 1 or matches[0] not in terms:
            raise ValueError('Missing or conflicting port')
        return matches[0]

    visited = set()

    def validate(k, scope, definition=None):
        if k in visited or k not in terms:
            raise ValueError('Repeated path, cycle or dangling raw occurrence')
        visited.add(k)
        n = terms[k]
        if n['scopeIds'] != scope or not set(n['termUses'] + n['typeUses']) <= set(scope):
            raise ValueError('Wrong local scope')
        if n['localHead'] and n['localHead'] not in scope:
            raise ValueError('Escaping local head')
        b = n['introduces']
        if b:
            if bindings[b]['owner'] != k or b in scope:
                raise ValueError('Invalid binder owner')
            child(n, 'body')
            if n['kind'] == 'lambda' and bindings[b]['definition'] != definition:
                raise ValueError('Unexpected local producer')
        if n['kind'] == 'let' and bindings[b]['isProof']:
            if bindings[b]['definition'] != child(n, 'value'):
                raise ValueError('Wrong let producer')
        if n['proofLet']:
            continuation = terms[child(n, 'argument', 3)]
            if bindings[continuation['introduces']]['definition'] != child(n, 'argument', 2):
                raise ValueError('Inconsistent proof definition')
        for port in n['inputs']:
            value = None
            if n['proofLet'] and (port['role'], port['index']) == ('argument', 3):
                value = child(n, 'argument', 2)
            validate(port['producer'], scope + [b] if port['role'] == 'body' else scope, value)

    validate('term:proof', [])
    if visited != terms.keys():
        raise ValueError('Detached occurrence')

    # Only align leading lambdas against syntactically present pi binders.
    root, statement, interface = 'term:proof', context['statement'], []
    while statement[0] == 'pi':
        n = terms[root]
        if n['kind'] != 'lambda':
            return {'status': 'unresolved', 'reason': 'theorem telescope not exposed'}
        interface.append(n['introduces'])
        root, statement = child(n, 'body'), statement[4]
    body = terms[root]
    offered = [b for b in interface if bindings[b]['isProof']]
    events, active, rewrites = {}, set(), {}

    def resolve(k):
        if k in active:
            raise ValueError('Cycle in producer links')
        if k in events:
            return k
        if k in rewrites:
            return rewrites[k]['producer']
        active.add(k)
        n = terms[k]
        if n['kind'] == 'hypothesis':
            b = bindings[n['localHead']]
            if not b['isProof']:
                raise ValueError('Non-proof in hypothesis position')
            producer = resolve(b['definition']) if b['definition'] else b['id']
            rewrites[k] = {'producer': producer, 'via': b['id']}
        elif n['proofLet'] or (n['kind'] == 'let' and bindings[n['introduces']]['isProof']):
            cont = terms[child(n, 'argument', 3)] if n['proofLet'] else n
            producer = resolve(child(cont, 'body'))
            rewrites[k] = {'producer': producer, 'via': cont['introduces']}
        else:
            ports = []
            for p in n['inputs']:
                raw = p['producer']
                if p['role'] == 'head' and terms[raw]['kind'] == 'reference':
                    continue  # the constant is already retained as the rule head
                ports.append({**p, 'producer': resolve(raw), 'evidence': raw, 'status': 'present'})
            support = set()
            for p in ports:
                dep = p['producer']
                if dep in bindings:
                    support.add(dep)
                else:
                    support.update(events[dep]['freeProofInputs'])
            support.discard(n['introduces'])  # discharge at a lambda
            candidates = []
            for bid, block in blocks.items():
                if n['reference'] and any(n['reference'] in evidence[o]['referencedDeclarations']
                                          for o in block['observations']):
                    candidates.append(bid)
                    block['candidateEvents'].append(k)
            events[k] = {'id': k, 'kind': n['kind'], 'type': n['type'], 'scope': n['scopeIds'],
                         'reference': n['reference'], 'introduces': n['introduces'],
                         'inputs': ports, 'freeProofInputs': sorted(support),
                         'directOffered': [p['producer'] for p in ports if p['producer'] in offered],
                         'candidateBlocks': candidates, 'granularity': 'unavailable',
                         'reason': 'Reference co-occurrence cannot localize this event',
                         'evidence': k, 'claimStatus': 'present'}
            producer = k
        active.remove(k)
        return producer

    result = resolve(root)
    unused = [b['id'] for b in bindings.values() if b['definition'] and
              not any(w['via'] == b['id'] and terms[k]['kind'] == 'hypothesis'
                      for k, w in rewrites.items())]
    extra = {}
    if 'identifierTokens' in context['coverage']:
        tokens = identifier_index(evidence, events)
        if len(tokens) != context['coverage']['identifierTokens']:
            raise ValueError('Missing identifier evidence')
        extra = {'identifierEvidence': tokens,
                 'identifierPartial': bool(context['coverage']['identifierRefsTruncated']
                                           or context['coverage']['identifierUnmapped'])}
    return {**extra, 'status': 'projected', 'profile': 'proof-ports-v1', 'root': result, 'body': root,
            'interface': interface, 'events': list(events.values()), 'blocks': blocks,
            'witnesses': rewrites, 'definitionsWithoutReachableProofPort': unused, 'assertionGraph': 'unresolved',
            'assumptions': [{'id': b, 'slot': bindings[b]['slot'], 'display': bindings[b]['name'],
                             'occursInBody': b in body['termUses'],
                             'directUses': [{'consumer': k, **p} for k, event in events.items()
                                            for p in event['inputs'] if p['producer'] == b],
                             'downstream': [k for k, event in events.items() if b in event['freeProofInputs']],
                             'routeNecessity': 'unknown', 'statementNecessity': 'unknown'}
                            for b in offered]}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    raw = json.loads(args.input.read_bytes())
    out = {case['label']: project(case['context']) for case in raw['cases']}
    with args.output.open('x', encoding='utf-8') as handle:
        json.dump(out, handle, indent=2, ensure_ascii=False)
