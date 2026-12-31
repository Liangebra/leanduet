from copy import deepcopy
import hashlib
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch
import server
from scripts.proof_dependencies import identifier_index, project


class ProjectBenchmarkTests(unittest.TestCase):
    def setUp(self):
        self.cases = [
            dict(label='A', path='Example.lean', declaration='a', sha256='a' * 64),
            dict(label='B', path='Example.lean', declaration='b', sha256='a' * 64),
        ]

    @patch('server.semantic.project_benchmark_contexts')
    def test_invalid_pair_never_extracts(self, extract):
        for cases in (
            self.cases[:1],
            [self.cases[0], dict(self.cases[1], label='A')],
            [self.cases[0], dict(self.cases[0], label='B')],
            [self.cases[0], dict(self.cases[1], explanation='reference answer')],
        ):
            with self.assertRaises(ValueError):
                server.project_benchmark_evidence('project', cases)
        extract.assert_not_called()

    def test_observed_references_keep_evidence_roles(self):
        result = server.benchmark_observed_references({'coverage': {'partial': True}, 'evidence': [
            {'id': 'term:root', 'reference': 'Nat.add_comm', 'kind': 'reference'},
            {'id': 'source:0', 'referencedDeclarations': ['Nat.add_comm', 'Nat.add_comm']},
            {'id': 'source:1', 'referencedDeclarations': ['Nat.add_assoc']},
        ]})
        self.assertEqual(result['term'], {'Nat.add_comm': ['term:root']})
        self.assertEqual(result['source'], {'Nat.add_assoc': ['source:1'], 'Nat.add_comm': ['source:0']})
        self.assertTrue(result['partial'])

    def test_local_observations_do_not_merge_indices(self):
        result = server.benchmark_local_observations({'evidence': [
            {'id': 'term:0', 'scope': [{'contextIndex': 0, 'name': 'h', 'usedInTerm': True}]},
            {'id': 'term:1', 'scope': [{'contextIndex': 0, 'name': 'k', 'usedInType': True}]},
            {'id': 'source:0', 'sourceRange': {'startByte': 1, 'endByte': 2}, 'opaque': True},
        ]})
        self.assertEqual(result['stepAlignment'], 'not_established')
        self.assertEqual([x['locals'][0]['name'] for x in result['observations'][:2]], ['h','k'])
        self.assertEqual(result['observations'][2]['localization'], 'unavailable')

    def test_projection_failure_is_not_absence(self):
        nodes, bindings = server.semantic._benchmark_occurrences({'unavailable': 'budget'})
        self.assertEqual((nodes, bindings), ([], []))
        for flag in ('omittedProofArguments', 'opaque', 'truncated'):
            context = {'evidence': [{'id': 'term:x', flag: 1}]}
            obs = server.benchmark_local_observations(context)
            self.assertTrue(obs['observations'][0]['scopePartial'])

    def test_unsorted_overlapping_identifier_spans(self):
        text = 'π\nα γ\nλ'
        raw = text.encode()
        # Adapter inserted at byte 0, command wrapper just before α.
        trace = {'identifierRefs': [{'sourceRange': {'startByte': a+7, 'endByte': b+7}}
                                     for a,b in [(9,11), (3,5), (6,8)]],
                 'tactics': [{'sourceRange': {'startByte': 10, 'endByte': 18}}]}
        server.semantic._remap_project_trace_ranges(trace, text, 0, 2, 3, 5)
        for row in trace['tactics'] + trace['identifierRefs']:
            span = row['sourceRange']
            for key in ('start', 'end'):
                self.assertEqual(span[key], server.semantic._source_position(raw, span[key+'Byte']))

    def test_identifier_conflicts_and_range_checks(self):
        raw = 'π α'.encode()
        span = {'startByte': 3, 'endByte': 5}
        obs = {'reference': 'A', 'sourceRange': span}
        tokens, omitted = server.semantic._identifier_evidence(
            {'identifierRefs': [obs, obs, dict(obs, reference='B'),
                                dict(obs, reference='Self'), dict(obs, sourceRange=None)]},
            raw, 0, len(raw), 'Self')
        self.assertEqual(omitted, 1)
        self.assertEqual(len(tokens), 1)
        token = tokens[0]
        self.assertEqual((token['heads'], token['spelling'], token['observations']), (['A','B'], 'α', 3))
        ev = {'declaration': {'source': raw.decode(), 'sourceRange': {'startByte': 0, 'endByte': 5}},
              token['id']: token}
        events = {'e1': {'reference': 'A'}, 'e2': {'reference': 'A'}}
        entry = identifier_index(ev, events)[token['id']]
        self.assertEqual(entry['candidateEvents'], ['e1', 'e2'])
        self.assertEqual(entry['alignment'], 'unknown')
        token['sourceRange'] = dict(span, startByte=4)
        with self.assertRaises(ValueError):
            identifier_index(ev, events)

    def test_only_temporary_hygiene_component_is_normalized(self):
        name = 'x._@.Pilot..leanduet-trace-abc._hyg.12'
        rows = [{'name': name}, {'name': 'h'}, {'name': 'x._@.Other._hyg.12'}]
        trace = {'tactics': [{'referencedLocals': rows, 'syntax': name}]}
        server.semantic._stable_trace_names(trace, '.leanduet-trace-abc')
        self.assertEqual(rows, [{'name': name.replace('-abc', '')}, {'name': 'h'},
                                {'name': 'x._@.Other._hyg.12'}])
        self.assertEqual(trace['tactics'][0]['syntax'], name)

    @unittest.skipUnless(shutil.which('lake'), 'requires the Lean toolchain')
    def test_real_batch(self):
        src = """namespace Pilot
theorem a (p q : Prop) (f : p → q) (h : p) : q ∧ q := by
  have h := f h
  exact And.intro h h
theorem b (p q : Prop) (f : p → q) (h : p) : q ∧ q := ⟨id (f h), id (f h)⟩
theorem c (p : Prop) : (p → p) ∧ (p → p) := ⟨fun h => h, fun h => h⟩
theorem d (p : Prop) : p → p := fun h => h
end Pilot
"""
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / 'Sample.lean').write_bytes(src.encode())
            shutil.copy(server.semantic.ROOT / 'lean-toolchain', root)
            (root / 'lakefile.toml').write_text('name = "Toy"\n[[lean_lib]]\nname = "Sample"\n')
            cases = [dict(label=n, path='Sample.lean', declaration='Pilot.' + n,
                          sha256=hashlib.sha256(src.encode()).hexdigest()) for n in 'abcd']
            with self.assertRaises(server.semantic.ProjectSourceMismatch):
                server.project_benchmark_evidence(root, cases[:1] + [dict(cases[1], sha256='0'*64)])
            with patch.object(server.semantic, '_build_project_module',
                              wraps=server.semantic._build_project_module) as build:
                result = server.project_benchmark_evidence(root, cases)
                build.assert_called_once_with(root, 'Sample')
        pairs = result['statementComparisons']
        self.assertEqual([p['labels'] for p in pairs],
                         [['a','b'], ['a','c'], ['a','d'], ['b','c'], ['b','d'], ['c','d']])
        self.assertEqual([p['statementDefEq'] for p in pairs], [True] + [False]*5)
        a, b, c, d = result['cases']
        self.assertNotIn('f', a['observedReferences']['term'])
        self.assertIn('And.intro', a['observedReferences']['term'])
        ctx = a['context']
        self.assertTrue(ctx['coverage']['sourceBlocks'])
        old, new = [x for x in ctx['bindings'] if x['name'] == 'h']
        self.assertNotEqual(old['id'], new['id'])
        self.assertTrue(new['definition'])
        self.assertEqual(sum(n.get('localHead') == new['id'] for n in ctx['evidence']), 2)
        siblings = [x for x in c['context']['bindings'] if x['name'] == 'h']
        self.assertEqual(len({x['slot'] for x in siblings}), 1)
        self.assertEqual(len({x['id'] for x in siblings}), 2)
        graph = project(ctx)
        events = {e['id']: e for e in graph['events']}
        ports = events[graph['root']]['inputs']
        self.assertEqual([p['index'] for p in ports], [2, 3])
        self.assertEqual([p['producer'] for p in ports], [new['definition']]*2)
        self.assertEqual(len({p['evidence'] for p in ports}), 2)
        self.assertIn(old['id'], events[graph['root']]['freeProofInputs'])
        self.assertNotIn(old['id'], events[graph['root']]['directOffered'])
        token, = [t for t in graph['identifierEvidence'].values() if t['spelling'] == 'And.intro']
        self.assertEqual(token['candidateEvents'], [graph['root']])
        self.assertEqual(token['alignment'], 'unknown')
        self.assertFalse(any('f' in t['heads'] for t in graph['identifierEvidence'].values()))
        clipped = deepcopy(ctx)
        clipped['coverage']['identifierRefsTruncated'] = True
        self.assertTrue(project(clipped)['identifierPartial'])
        clipped['coverage']['identifierTokens'] += 1
        with self.assertRaises(ValueError):
            project(clipped)
        repeated = project(b['context'])
        ids = [t for t in repeated['identifierEvidence'].values() if t['spelling'] == 'id']
        self.assertEqual(len(ids), 2)
        self.assertEqual([len(t['candidateEvents']) for t in ids], [2, 2])
        self.assertNotEqual(ids[0]['sourceRange'], ids[1]['sourceRange'])
        self.assertEqual(len({p['producer'] for e in repeated['events']
                              if e['id'] == repeated['root'] for p in e['inputs']}), 2)
        shuffled = deepcopy(ctx)
        shuffled['evidence'].reverse()
        self.assertEqual(project(shuffled)['events'], graph['events'])
        for key in ('scopeIds', 'inputs'):
            bad = deepcopy(ctx)
            node = next(n for n in bad['evidence'] if n['id'] == new['definition'])
            if key == 'scopeIds':
                node[key].append(new['id'])
            else:
                node[key][0]['producer'] = node['id']
            with self.assertRaises(ValueError):
                project(bad)
        partial = deepcopy(ctx)
        partial['evidence'][1]['omittedProofArguments'] = 1
        self.assertEqual(project(partial)['status'], 'unresolved')
        for bundle in result['cases']:
            context = bundle['context']
            self.assertIsNone(context['coverage']['projectionFailure'])
            for row in context['evidence']:
                if row['id'].startswith('term:'):
                    self.assertIsNone(row['sourceRange'])
                if row.get('sourceRange'):
                    span = row['sourceRange']
                    self.assertTrue(src.encode()[span['startByte']:span['endByte']].decode())
