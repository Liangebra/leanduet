import unittest
from scripts import fidelity_alignment as alignment


def span(source, text):
    start = source.encode().index(text.encode())
    return {"startByte": start, "endByte": start + len(text.encode())}


def step(source, text, name):
    return {"id": name, "sourceNodeIds": ["source:" + name], "leanRange": span(source, text), "leanExcerpt": text}


class FidelityAlignmentTests(unittest.TestCase):
    def test_broad_wrapper_cannot_validate_comment_or_partial_tactic(self):
        source = "theorem demo (P : Prop) (h : P) : P := by\n  -- 说明\n  exact h\n"
        trace = {"declarationRange": span(source, source.strip()), "tactics": [
            {"sourceRange": span(source, "by\n  -- 说明\n  exact h")},
            {"sourceRange": span(source, "exact h"), "contextAvailable": True,
             "goalsBefore": [{"target": "P", "localContext": [{"name": "h", "type": "P"}]}]},
        ]}
        result = alignment.align_steps(source, [
            step(source, "-- 说明", "comment"), step(source, "exact", "fragment"),
            step(source, "exact h", "actual"),
        ], {"demo": trace})
        self.assertEqual([x["status"] for x in result["steps"]],
                         ["no_mapped_tactic_observation", "partial_overlap_only", "contains_tactic_observation"])
        self.assertEqual(len(result["observations"]), 1)
        self.assertEqual(result["observations"][0]["goalsBefore"][0]["target"], "P")
        self.assertEqual(result["fidelityStatus"], "unreviewed")

    def test_stale_quote_refused(self):
        source = "theorem demo : True := True.intro"
        record = step(source, "True.intro", "x")
        record["leanExcerpt"] = "by trivial"
        with self.assertRaisesRegex(ValueError, "exact candidate revision"):
            alignment.align_steps(source, [record], {})

    def test_term_proof_without_tactics_is_inconclusive(self):
        source = "theorem demo : True := True.intro"
        result = alignment.align_steps(source, [step(source, "True.intro", "term")],
            {"demo": {"declarationRange": span(source, source), "tactics": []}})
        self.assertEqual(result["steps"][0]["status"], "no_mapped_tactic_observation")
        self.assertEqual(result["fidelityStatus"], "unreviewed")


if __name__ == "__main__":
    unittest.main()
