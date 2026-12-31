import hashlib
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from scripts.proof_certainty import proof_certainty
from scripts.proof_references import enumerate_alignments


def subsets(items):
    for n in range(len(items) + 1):
        for chosen in combinations(items, n):
            yield set(chosen)


def models(atoms, facts, rules):
    # Truth-table oracle. No forward chaining or iteration to a fixed point.
    for model in subsets(atoms):
        if facts <= model and all(not body <= model or head in model for body, head in rules):
            yield model


class CertaintyTests(unittest.TestCase):
    def test_alternative_routes_and_incompatible_premises(self):
        rules = [(['producer'], 'citation'), (['left'], 'producer'),
                 (['right'], 'producer'), (['left', 'right'], 'both')]
        rows = [['left'], ['right']]
        result = proof_certainty(rows, rules, complete=True)
        self.assertEqual(result['certain'], ['citation', 'producer'])
        self.assertEqual(result['unsupported'], ['both'])
        self.assertEqual(result['contingent'], {
            'left': {'supported': 0, 'unsupported': 1},
            'right': {'supported': 1, 'unsupported': 0}})
        # Intersecting first loses the citation. Pooling first invents "both".
        self.assertEqual(proof_certainty([[]], rules, complete=True)['certain'], [])
        pooled = proof_certainty([['left', 'right']], rules, complete=True)
        self.assertIn('both', pooled['certain'])

    def test_no_vacuity_or_implicit_completeness(self):
        for rows, flag in (([], False), (None, True), ([[], None], True), ([['a']], 1)):
            self.assertEqual(proof_certainty(rows, [], complete=flag), {'decision': 'unresolved'})
        self.assertEqual(proof_certainty([], [([], 'a')], complete=True), {'decision': 'conflict'})
        self.assertEqual(proof_certainty([[]], [([], 'a')], complete=True)['certain'], ['a'])
        self.assertEqual(proof_certainty([['a']], []), {'decision': 'unresolved'})
        for rows in (['ab'], [['']], [[None]], [[True]]):
            with self.assertRaises(ValueError):
                proof_certainty(rows, [], complete=True)
        for rule in (('ab', 'c'), ([], None), ([],), 'ab'):
            with self.assertRaises(ValueError):
                proof_certainty([[]], [rule], complete=True)

    def test_same_marginals_different_joint_claims(self):
        together = [['A0', 'B0'], ['A1', 'B1']]
        apart = [['A0', 'B1'], ['A1', 'B0']]
        self.assertEqual(sorted(sum(together, [])), sorted(sum(apart, [])))
        rules = [(['A0', 'B0'], 'same'), (['A1', 'B1'], 'same')]
        self.assertEqual(proof_certainty(together, rules, complete=True)['certain'], ['same'])
        self.assertEqual(proof_certainty(apart, rules, complete=True)['unsupported'], ['same'])
        mixed = proof_certainty(together + apart, rules, complete=True)
        self.assertIn('same', mixed['contingent'])

    def test_one_omitted_alignment_can_invent_certainty(self):
        rows = [[f'{i}:{j}' for i, j in enumerate(p)] for p in permutations(range(4))]
        for i in range(len(rows)):
            partial = rows[:i] + rows[i + 1:]
            # Ask whether the true alignment differs from the omitted one.
            rules = [(row, 'different') for row in partial]
            out = proof_certainty(rows, rules, complete=True)
            self.assertEqual(out['contingent']['different']['unsupported'], i)
            self.assertEqual(proof_certainty(partial, rules), {'decision': 'unresolved'})
            # Deliberately break the caller contract to expose the boundary.
            self.assertIn('different', proof_certainty(partial, rules, complete=True)['certain'])

    def test_cycle_needs_a_seed_in_each_alignment(self):
        rules = [(['a'], 'b'), (['b'], 'a')]
        self.assertEqual(proof_certainty([[]], rules, complete=True)['unsupported'], ['a', 'b'])
        self.assertEqual(proof_certainty([['a'], ['b']], rules, complete=True)['certain'], ['a', 'b'])
        self.assertEqual(proof_certainty([['a'], []], rules, complete=True)['certain'], [])

    def test_exhaustive_two_rule_truth_tables(self):
        atoms = 'abc'
        rows = list(subsets(atoms))
        implications = list(product(rows, atoms))
        count = 0
        for rules in combinations_with_replacement(implications, 2):
            entailed = [set.intersection(*models(atoms, row, rules)) for row in rows]
            for i, j in combinations_with_replacement(range(len(rows)), 2):
                left, right = entailed[i], entailed[j]
                out = proof_certainty([rows[i], rows[j]], rules, complete=True)
                self.assertEqual(set(out['certain']), left & right)
                self.assertEqual(set(out['contingent']), left ^ right)
                vocabulary = rows[i] | rows[j] | rules[0][0] | rules[1][0] | {r[1] for r in rules}
                self.assertEqual(set(out['unsupported']), vocabulary - (left | right))
                for atom, pair in out['contingent'].items():
                    self.assertIn(atom, (left, right)[pair['supported']])
                    self.assertNotIn(atom, (left, right)[pair['unsupported']])
                count += 1
        self.assertEqual(count, 10800)

    @unittest.skipUnless(shutil.which('lean'), 'requires Lean')
    def test_lean_specification(self):
        root = Path(__file__).resolve().parents[1]
        subprocess.run(['lean', '-DwarningAsError=true', 'research/ProofCertainty.lean'], cwd=root, check=True)

    @unittest.skipUnless(shutil.which('lake'), 'requires Lake')
    def test_shared_producer_in_native_projection(self):
        import server
        from scripts.proof_dependencies import project

        src = """theorem beforeEdit (p : Prop) (h : p) : p ∧ p := And.intro h h
theorem afterEdit (q : Prop) (x : q) : q ∧ q := ⟨x, x⟩
""".encode()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'Pair.lean').write_bytes(src)
            shutil.copy(server.semantic.ROOT / 'lean-toolchain', root)
            (root / 'lakefile.toml').write_text('name = "Toy"\n[[lean_lib]]\nname = "Pair"\n')
            cases = [dict(label=n, declaration=n, path='Pair.lean',
                          sha256=hashlib.sha256(src).hexdigest()) for n in ('beforeEdit', 'afterEdit')]
            batch = server.project_benchmark_evidence(root, cases)
        self.assertTrue(batch['statementComparisons'][0]['statementDefEq'])
        graphs = [project(case['context']) for case in batch['cases']]

        def root_ports(graph):
            self.assertEqual(graph['status'], 'projected')
            ports = next(e['inputs'] for e in graph['events'] if e['id'] == graph['root'])
            self.assertEqual(len(ports), 2)
            self.assertEqual(len({p['evidence'] for p in ports}), 2)
            self.assertEqual(len({p['producer'] for p in ports}), 1)
            return ports

        old, new = map(root_ports, graphs)

        # Both bijections are allowed by this example's explicit policy:
        # ignore the two argument indices, retain producer sharing.
        def use(src, dst):
            return f"{src['evidence']} -> {dst['evidence']}"

        rows = [[use(a, b) for a, b in zip(old, order)] for order in (new, new[::-1])]
        rules = [([use(old[0], p)], p['producer']) for p in new]
        # Read exact consumer IDs; the fixture's root IDs need not be stable.
        before_root, after_root = graphs[0]['root'], graphs[1]['root']
        old_sites = [(before_root, i) for i in range(len(old))]
        new_sites = [(after_root, i) for i in range(len(new))]
        domains = {site: new_sites for site in old_sites}
        family = enumerate_alignments(*graphs, required=old_sites,
                                      candidates=domains, complete=True)
        self.assertTrue(family['complete'])
        actual_rows = [[use(old[i], new[row[site][1]])
                        for i, site in enumerate(old_sites)]
                       for row in family['alignments']]
        self.assertEqual({frozenset(row) for row in actual_rows},
                         {frozenset(row) for row in rows})
        out = proof_certainty(actual_rows, rules, complete=family['complete'])
        self.assertEqual(out['certain'], [new[0]['producer']])
        self.assertEqual(set(out['contingent']), set(rows[0] + rows[1]))
