import unittest
from copy import deepcopy
from itertools import permutations, product

from scripts.proof_dependencies import project
from scripts.proof_references import enumerate_alignments, exact_path_domains, trace_reference
from scripts.proof_certainty import proof_certainty


def graph(consumer, word):
    ports = [dict(status='present', producer=p, role='argument', index=i+2,
                  evidence=f'term:{consumer}.{i}') for i, p in enumerate(word)]
    return dict(status='projected', profile='proof-ports-v1', root=consumer,
                events=[dict(id=consumer, scope=sorted(set(word)), inputs=ports)])


def projected_pair():
    # Synthetic native occurrences: one let-bound proof used twice.
    def term(name, kind, inputs=(), **kw):
        return dict(id='term:' + name, kind=kind, termUses=[], typeUses=[],
                    localHead=kw.get('head'), scopeIds=kw.get('scope', []),
                    introduces=kw.get('binder'), proofLet=False, reference=None,
                    type='P', inputs=[dict(role=r, index=i, producer='term:' + p)
                                      for r, i, p in inputs])

    nodes = [term('proof', 'let', [('value', None, 'value'), ('body', None, 'pair')],
                  binder='h'), term('value', 'reference'),
             term('pair', 'app', [('argument', 2, 'a'), ('argument', 3, 'b')], scope=['h']),
             term('a', 'hypothesis', scope=['h'], head='h'),
             term('b', 'hypothesis', scope=['h'], head='h')]
    binding = dict(id='h', owner='term:proof', definition='term:value', isProof=True)
    return project(dict(evidence=nodes, coverage={}, proofStatus='complete',
                        bindings=[binding], statement=['const']))


class ReferenceTests(unittest.TestCase):
    def test_shared_definition_does_not_identify_occurrence(self):
        before, after = graph('old', 'xx'), projected_pair()
        saved = deepcopy(after)
        a, b = ('term:pair', 0), ('term:pair', 1)
        domains = {('old', i): [a, b] for i in range(2)}
        report = trace_reference(before, after, required=domains, candidates=domains,
                                 focus=('old', 0), complete=True)
        self.assertEqual(report['decision'], 'producer_only')
        self.assertEqual(report['producer'], 'term:value')
        self.assertNotIn('port', report)
        self.assertEqual({m['old', 0] for m in report['witnesses']}, {a, b})
        self.assertEqual(after, saved)

    def test_joint_constraints_can_force_one_port(self):
        domains = {('c', 0): [('c', 0), ('c', 1)], ('c', 1): [('c', 0)]}
        report = trace_reference(graph('c', 'xy'), graph('c', 'xy'), required=domains,
                                 candidates=domains, focus=('c', 0), complete=True)
        self.assertEqual((report['decision'], report['port']), ('unique_port', ('c', 1)))

    def test_insertion_and_unrelated_ambiguity(self):
        before, after = graph('old', 'xy'), graph('new', 'zyyx')
        a, b = ('old', 0), ('old', 1)
        domains = {a: [('new', 3)], b: [('new', 1), ('new', 2)]}
        for focus, expected in [(a, 'unique_port'), (b, 'producer_only')]:
            report = trace_reference(before, after, required=[a, b], candidates=domains,
                                     focus=focus, complete=True)
            self.assertEqual(report['decision'], expected)

    def test_missing_is_not_impossible(self):
        old, new = graph('a', 'x'), graph('b', 'y')
        site, port = ('a', 0), ('b', 0)

        def check(domains, **kw):
            return trace_reference(old, new, required=[site], candidates=domains,
                                   focus=site, **kw)['decision']

        self.assertEqual(check({site: [port]}), 'unresolved')
        for domains in [{}, {site: None}, {site: [('b', False)]}, {site: [('z', 2)]}]:
            self.assertEqual(check(domains, complete=True), 'unresolved')
        self.assertEqual(check({site: []}, complete=True), 'conflict')
        new['events'][0]['scope'] = []
        self.assertEqual(check({site: [port]}, complete=True), 'unresolved')
        new.update(status='unresolved')
        self.assertEqual(check({site: [port]}, complete=True), 'unresolved')

    def test_all_three_use_relations_against_enumeration(self):
        # Every partition of three sites on each side, all 2^9 candidate relations.
        words = ['xxx', 'xxy', 'xyx', 'xyy', 'xyz']
        left = [('a', i) for i in range(3)]
        right = [('b', i) for i in range(3)]
        for old, new in product(words, repeat=2):
            before, after = graph('a', old), graph('b', new)
            valid = [perm for perm in permutations(range(3))
                     if all((old[i] == old[j]) == (new[perm[i]] == new[perm[j]])
                            for i, j in product(range(3), repeat=2))]
            for mask in range(512):
                domains = {s: [p for j, p in enumerate(right) if mask & (1 << (3*i+j))]
                           for i, s in enumerate(left)}
                solutions = [{s: right[j] for s, j in zip(left, perm)} for perm in valid
                             if all(right[j] in domains[left[i]] for i, j in enumerate(perm))]
                report = trace_reference(before, after, required=left, candidates=domains,
                                         focus=left[0], complete=True)
                ports = {m[left[0]] for m in solutions}
                producers = {new[j] for _, j in ports}
                expected = ('conflict' if not ports else 'unique_port' if len(ports) == 1
                            else 'producer_only' if len(producers) == 1 else 'ambiguous')
                self.assertEqual(report['decision'], expected, (old, new, mask))
                for witness in report.get('witnesses', []):
                    self.assertIn(witness, solutions)
                if len(ports) == 1:
                    self.assertIn(report['port'], ports)
                if len(producers) == 1:
                    self.assertIn(report['producer'], producers)
                if expected == 'ambiguous':
                    self.assertEqual(len({new[m[left[0]][1]] for m in report['witnesses']}), 2)


class AlignmentFamilyTests(unittest.TestCase):
    def test_unique_focus_is_not_a_unique_family(self):
        before, after = graph('old', 'xy'), graph('new', 'zyyx')
        a, b = ('old', 0), ('old', 1)
        domains = {a: [('new', 3)], b: [('new', 1), ('new', 2)]}
        saved = deepcopy(domains)
        ref = trace_reference(before, after, required=domains, candidates=domains,
                              focus=a, complete=True)
        self.assertEqual(ref['decision'], 'unique_port')
        self.assertEqual(len(ref['witnesses']), 1)
        family = enumerate_alignments(before, after, required=domains, candidates=domains,
                                      complete=True)
        self.assertTrue(family['complete'])
        self.assertEqual(len(family['alignments']), 2)
        def claims(row):
            return [f'{site}->{port}' for site, port in row.items()]
        out = proof_certainty([claims(row) for row in family['alignments']], [],
                              complete=family['complete'])
        self.assertEqual(out['certain'], [f'{a}->{domains[a][0]}'])
        self.assertEqual(len(out['contingent']), 2)
        self.assertEqual(domains, saved)

    def test_budget_and_missing_do_not_license_certainty(self):
        before, after = graph('a', 'xx'), graph('b', 'yy')
        a, b = ('a', 0), ('a', 1)
        x, y = ('b', 0), ('b', 1)
        domains = {a: [x, y, x], b: [x, y]}
        kw = dict(required=domains, candidates=domains)
        self.assertEqual(enumerate_alignments(before, after, **kw),
                         {'decision': 'unresolved'})
        r = enumerate_alignments(before, after, **kw, complete=True, max_checks=4)
        self.assertEqual(r, {'decision': 'unresolved', 'reason': 'budget'})
        r = enumerate_alignments(before, after, **kw, complete=True)
        self.assertEqual(len(r['alignments']), 2)
        for budget in (0, True, -1):
            with self.assertRaises(ValueError):
                enumerate_alignments(before, after, **kw, complete=True, max_checks=budget)
        self.assertEqual(enumerate_alignments(before, after, required=[a],
                         candidates={a: None}, complete=True), {'decision': 'unresolved'})

    def test_empty_family_and_empty_world_are_distinct(self):
        before, after = graph('a', 'x'), graph('b', 'y')
        a = ('a', 0)
        for domains, expected in [({a: []}, []), ({}, [{}])]:
            r = enumerate_alignments(before, after, required=domains,
                                     candidates=domains, complete=True)
            self.assertEqual(r, {'decision': 'enumerated', 'complete': True,
                                 'alignments': expected})

    def test_native_occurrence_projection(self):
        before, after = graph('a', 'xx'), projected_pair()
        ports = [('term:pair', 0), ('term:pair', 1)]
        domains = {('a', i): ports for i in range(2)}
        r = enumerate_alignments(before, after, required=domains,
                                 candidates=domains, complete=True)
        self.assertEqual({tuple(row[s] for s in domains) for row in r['alignments']},
                         set(permutations(ports)))

    def test_all_three_site_candidate_relations(self):
        words = ['xxx', 'xxy', 'xyx', 'xyy', 'xyz']
        left, right = [('a', i) for i in range(3)], [('b', i) for i in range(3)]
        for old, new in product(words, repeat=2):
            before, after = graph('a', old), graph('b', new)
            valid = [p for p in permutations(range(3))
                     if all((old[i] == old[j]) == (new[p[i]] == new[p[j]])
                            for i, j in product(range(3), repeat=2))]
            for mask in range(512):
                domains = {s: [p for j, p in enumerate(right) if mask & (1 << (3*i+j))]
                           for i, s in enumerate(left)}
                expected = {tuple(right[j] for j in p) for p in valid
                            if all(right[j] in domains[left[i]] for i, j in enumerate(p))}
                r = enumerate_alignments(before, after, required=left,
                                         candidates=domains, complete=True)
                actual = [tuple(row[s] for s in left) for row in r['alignments']]
                self.assertTrue(r['complete'])
                self.assertEqual(set(actual), expected, (old, new, mask))
                self.assertEqual(len(actual), len(expected))


class ExactPathTransportTests(unittest.TestCase):
    def test_complete_family_includes_all_ports_and_shared_uses(self):
        before = projected_pair()
        after = deepcopy(before)
        after['events'].reverse()  # storage order is not a proof address
        for event in after['events']:
            event['candidateBlocks'] = ['different source block']
        after['identifierEvidence'] = {'unrelated': {'spelling': 'renamed'}}
        domains = exact_path_domains(before, after, kernel_alpha_equal=True)
        expected = {(e['id'], i): ((e['id'], i),)
                    for e in before['events'] for i in range(len(e['inputs']))}
        self.assertEqual(domains, expected)
        self.assertEqual(len(domains), 2)
        family = enumerate_alignments(before, after, required=domains,
                                      candidates=domains, complete=True,
                                      max_checks=len(domains) + 1)
        self.assertEqual(family['alignments'], [{s: s for s in domains}])
        for focus in domains:
            result = trace_reference(before, after, required=domains,
                                     candidates=domains, focus=focus, complete=True)
            self.assertEqual(result['port'], focus)

    def test_equal_graphs_without_independent_evidence_remain_unresolved(self):
        before = projected_pair()
        for evidence in (False, None, 1, 'true'):
            self.assertIsNone(exact_path_domains(before, deepcopy(before),
                                               kernel_alpha_equal=evidence))

    def test_changes_fail_closed_even_with_external_alpha_evidence(self):
        before = projected_pair()
        def pair(g):
            return next(e for e in g['events'] if e['id'] == 'term:pair')
        edits = [
            lambda g: pair(g)['inputs'].reverse(),
            lambda g: pair(g)['inputs'][0].update(evidence='different'),
            lambda g: pair(g)['inputs'][0].update(status='missing'),
            lambda g: pair(g)['inputs'][0].update(producer='h'),
            lambda g: pair(g).update(scope=[]),
            lambda g: pair(g).update(reference='changed'),
            lambda g: g.update(root='different'),
            lambda g: g['witnesses'].clear(),
            lambda g: g.pop('interface'),
            lambda g: g['events'].append(deepcopy(pair(g))),
            lambda g: g.update(status='unresolved'),
        ]
        for edit in edits:
            after = deepcopy(before)
            edit(after)
            self.assertIsNone(exact_path_domains(before, after, kernel_alpha_equal=True))

    def test_zero_ports_is_a_complete_empty_domain(self):
        g = dict(status='projected', profile='proof-ports-v1', root='h',
                 body='term:proof', interface=['h'], events=[],
                 witnesses={}, definitionsWithoutReachableProofPort=[])
        domains = exact_path_domains(g, deepcopy(g), kernel_alpha_equal=True)
        self.assertEqual(domains, {})
        family = enumerate_alignments(g, g, required=domains, candidates=domains,
                                      complete=True)
        self.assertEqual(family['alignments'], [{}])
