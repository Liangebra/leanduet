import unittest
from copy import deepcopy
from itertools import permutations, product

from scripts.proof_dependencies import project
from scripts.proof_references import trace_reference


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
