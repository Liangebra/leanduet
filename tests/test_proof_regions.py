import unittest
from itertools import product
from scripts.proof_regions import partition, compare_sites, inspect_region


def graph(**rows):
    return dict(status='projected', profile='proof-ports-v1', root='end',
                events=[dict(id=k, scope=['h'], inputs=[
                    dict(role='argument', index=i, producer=p, status='present')
                    for i, p in enumerate(inputs)]) for k, inputs in rows.items()])


class Regions(unittest.TestCase):
    def test_escape_and_promotion(self):
        g = graph(w=['h'], a=['w'], b=['w'], end=['a', 'b', 'w', 'w'])
        report = inspect_region(g, ['a', 'b'], ['w'])
        self.assertEqual([p['index'] for p in report['escaping']], [2, 3])
        self.assertEqual(report['decision'], 'escape')
        promoted = inspect_region(g, ['a', 'b', 'w'], [])
        self.assertEqual(promoted['decision'], 'closed')
        self.assertEqual(len(promoted['retained']), 4)
        g['events'].reverse()
        self.assertEqual(report, inspect_region(g, ['b', 'a'], ['w']))

    def test_closed_nonconvex(self):
        g = graph(a=['h'], q=['a'], b=['q'], end=['a', 'b'])
        report = inspect_region(g, ['a', 'b'], [])
        self.assertEqual(report['decision'], 'closed')
        self.assertFalse(report['quotientAcyclic'])
        self.assertEqual(report['returnProducers'], ['q'])
        self.assertTrue(inspect_region(g, ['a', 'b'], ['q'])['quotientAcyclic'])

    def test_unknown_and_invalid(self):
        g = graph(a=['h'], end=['a'])
        with self.assertRaises(ValueError):
            inspect_region(g, ['a'], ['end'])
        g['events'][0]['inputs'][0]['status'] = 'unknown'
        self.assertEqual(inspect_region(g, ['end'], ['a'])['decision'], 'unresolved')

    def test_joint_constraint(self):
        def run(a, b, anchors=None):
            return compare_sites(dict(enumerate(a)), dict(enumerate(b)),
                                 required=range(4), anchors=anchors)
        self.assertEqual(run('abab', 'baba')['decision'], 'same')
        self.assertEqual(run('abab', 'baba', {'fixed': ('a', 'a')})['decision'], 'different')
        self.assertEqual(set(run('abab', 'abba')['witnesses']), {'split', 'merge'})
        self.assertEqual(run('abc', 'abc')['decision'], 'unresolved')

    def test_partition_characterization(self):
        words = [dict(enumerate(w)) for w in product('abc', repeat=3)]
        for a, b in product(words, repeat=2):
            result = compare_sites(a, b, required=range(3))
            self.assertEqual(result['decision'] == 'same', partition(a) == partition(b))
