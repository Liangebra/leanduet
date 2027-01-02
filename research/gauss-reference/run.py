"""Read-only proof reference calibration on a disposable pinned Mathlib checkout."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from server import project_benchmark_evidence
from scripts.proof_dependencies import project
from scripts.proof_references import enumerate_alignments, trace_reference

PIN = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
LABELS = [('I', 'I'), ('Ialpha', 'Ialpha'), ('I_prime', "I'"), ('Gp', 'Gp')]
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def selected_use(context, graph):
    # This is a reviewer-selected anchor in a known fixture, not a general
    # heuristic for identifying induction hypotheses by their names.
    (binder,) = [b for b in context['bindings']
                 if b['isProof'] and b['name'].casefold() == 'ih']
    (site,) = [(e['id'], i) for e in graph['events']
               for i, p in enumerate(e['inputs']) if p['producer'] == binder['id']]
    row = next(e for e in graph['events'] if e['id'] == site[0])
    port = row['inputs'][site[1]]
    assert row['reference'] == 'congrArg'
    assert binder['id'] in row['scope']
    assert port['role'] == 'argument' and port['index'] == 5
    raw = next(e for e in context['evidence'] if e['id'] == port['evidence'])
    assert raw['localHead'] == binder['id']
    assert binder['id'] in raw['scopeIds']
    return binder, site, raw


def shape(graph):
    return [(e['id'], e['kind'], e['scope'], e['reference'], e['introduces'],
             [(p['role'], p['index'], p['producer'], p['evidence'], p['status'])
              for p in e['inputs']]) for e in graph['events']]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mathlib', type=Path, help='Disposable Mathlib v4.19.0 clone')
    parser.add_argument('output', type=Path, help='New JSON report')
    parser.add_argument('--evidence', type=Path, help='Optional new raw evidence JSON (~100 MB)')
    args = parser.parse_args()
    for p in (args.output, args.evidence):
        if p and p.exists():
            parser.error('Choose a new output path.')
    if args.evidence and args.output.resolve() == args.evidence.resolve():
        parser.error('Use separate report and evidence paths.')
    root = args.mathlib.resolve()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip()
    if revision != PIN:
        parser.error('Use the stated Mathlib v4.19.0 revision.')
    raw = (HERE / 'GaussReduced.lean').read_bytes()
    path = 'Mathlib/GaussReduced.lean'
    target = root / path
    # Never replace a project file. The fixture remains in the disposable clone.
    if target.exists():
        if target.read_bytes() != raw:
            parser.error('Existing GaussReduced.lean differs from the fixture.')
    else:
        with target.open('xb') as f:
            f.write(raw)
    cases = [dict(label=label, path=path, declaration='PD.Gauss.' + name,
                  sha256=sha(raw)) for label, name in LABELS]
    batch = project_benchmark_evidence(root, cases)
    assert all(p['statementDefEq'] for p in batch['statementComparisons'])
    contexts = {c['label']: c['context'] for c in batch['cases']}
    graphs = {label: project(c) for label, c in contexts.items()}
    assert all(g['status'] == 'projected' for g in graphs.values())
    assert all(set(c['axioms']) == AXIOMS for c in contexts.values())

    # Kernel-level proof alpha equivalence, not proof irrelevance or
    # statement definitional equality. The audit is independent of the projection.
    audit = subprocess.check_output(
        ['lake', 'env', 'lean', '-DwarningAsError=true', str(HERE / 'GaussAudit.lean')],
        cwd=root, text=True)
    assert 'I versus PD.Gauss.Ialpha, proof alpha equivalence: true' in audit
    assert "I versus PD.Gauss.I', proof alpha equivalence: false" in audit
    assert 'I versus PD.Gauss.Gp, proof alpha equivalence: false' in audit

    a, old, raw_a = selected_use(contexts['I'], graphs['I'])
    b, rename, raw_b = selected_use(contexts['Ialpha'], graphs['Ialpha'])
    c, step, raw_c = selected_use(contexts['I_prime'], graphs['I_prime'])
    assert a['type'] == b['type']
    assert a['owner'] == b['owner'] and a['slot'] == b['slot'] and old == rename
    assert shape(graphs['I']) == shape(graphs['Ialpha'])

    # Full proof alpha-equivalence and exact projected shape give a complete
    # singleton domain ONLY under this explicit raw path-preserving policy.
    positive = trace_reference(graphs['I'], graphs['Ialpha'], required=[old],
                               focus=old, candidates={old: [rename]}, complete=True)
    family = enumerate_alignments(graphs['I'], graphs['Ialpha'], required=[old],
                                  candidates={old: [rename]}, complete=True)
    assert positive['decision'] == 'unique_port'
    assert family['complete'] and len(family['alignments']) == 1

    # Extracted step: observed scoped candidate, but consumer context changed.
    # No complete relation for general route transport has been established.
    granularity = trace_reference(graphs['I'], graphs['I_prime'], required=[old],
                                  focus=old, candidates={old: [step]}, complete=False)
    assert granularity['decision'] == 'unresolved'
    # Pairing lacks the selected local induction binder; we do not match
    # unrelated binders even if their statements or names look similar.
    assert not any(b['isProof'] and b['name'].casefold() == 'ih'
                   for b in contexts['Gp']['bindings'])
    negative = trace_reference(graphs['I'], graphs['Gp'], required=[old],
                              focus=old, candidates={old: []}, complete=False)
    assert negative['decision'] == 'unresolved'
    # The existing identifier channel reports global constant references,
    # not an independently verified local source-to-term alignment.
    result = {
        'lean': subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=root, text=True).strip(),
        'mathlib': revision, 'fixtureSha256': sha(raw),
        'adapterRevision': subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        'statementComparisons': batch['statementComparisons'],
        'kernelProofAlphaEqualToI': {'Ialpha': True, 'I_prime': False, 'Gp': False},
        'cases': {label: {'axioms': sorted(c['axioms']), 'coverage': c['coverage'],
                          'projectedEvents': len(graphs[label]['events']),
                          'observedIdentifiers': len(graphs[label].get('identifierEvidence', {}))}
                  for label, c in contexts.items()},
        'focusedUse': {label: {'binderId': binder['id'], 'consumer': site[0], 'inputPosition': site[1],
                              'sourceRange': ev.get('sourceRange'),
                              'tokenCountIH': sum(t['spelling'].casefold() == 'ih'
                                  for t in graphs[label].get('identifierEvidence', {}).values())}
                       for label, binder, site, ev in [('I', a, old, raw_a),
                                    ('Ialpha', b, rename, raw_b), ('I_prime', c, step, raw_c)]},
        'decisions': {'Ialpha': positive['decision'], 'I_prime': granularity['decision'],
                      'Gp': negative['decision']},
        'assertionAlignment': 'unresolved',
        'limits': 'No general proof equivalence or source highlight inferred; completeness only for the exact alpha-renaming policy.'
    }
    if args.evidence:
        with args.evidence.open('x', encoding='utf-8') as f:
            json.dump(batch, f, ensure_ascii=False, separators=(',', ':'))
    with args.output.open('x', encoding='utf-8') as f:
        json.dump(result, f, ensure_ascii=False, indent=2)
        f.write('\n')
    print(json.dumps(result['decisions'], ensure_ascii=False))


if __name__ == '__main__':
    main()
