import unittest
from scripts.proof_boundary import inspect_cut


def graph(**rows):
    return dict(status='projected', profile='proof-ports-v1', root='end',
                events=[dict(id=k, inputs=[dict(producer=p, role='argument',
                                                index=i, status='present')
                                          for i, p in enumerate(inputs)])
                        for k, inputs in rows.items()])


class CutTests(unittest.TestCase):
    def test_internal_fanout_and_retained_fanout(self):
        g = graph(x=['h'], y=['x', 'x'], end=['y', 'y'])
        cut = inspect_cut(g, 'y', ['x'])
        self.assertEqual(cut['decision'], 'closed')
        self.assertEqual([e['position'] for e in cut['retained']], [0, 1])
        self.assertEqual([e['producer'] for e in cut['incoming']], ['h'])

    def test_external_occurrences(self):
        g = graph(x=['h'], y=['x'], end=['y', 'x', 'x'])
        cut = inspect_cut(g, 'y', ['x'])
        self.assertEqual(cut['decision'], 'escape')
        self.assertEqual([e['index'] for e in cut['escaping']], [1, 2])
        self.assertEqual(inspect_cut(g, 'x', [])['decision'], 'closed')

    def test_distinct_producers(self):
        g = graph(x=['h'], z=['h'], y=['x'], end=['y', 'z'])
        self.assertEqual(inspect_cut(g, 'y', ['x'])['decision'], 'closed')
        with self.assertRaises(ValueError):
            inspect_cut(g, 'y', ['z'])

    def test_incomplete(self):
        g = graph(x=['h'], end=['x'])
        g['events'][0]['inputs'][0]['status'] = 'unknown'
        self.assertEqual(inspect_cut(g, 'end', ['x']), {'decision': 'unresolved'})
