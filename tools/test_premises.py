"""Regression tests for premise coverage, evidence and shared inputs."""

import unittest

from premises import review_records, classify, inventory, render, scoped_readings, COVERAGE_ONLY


class Premises(unittest.TestCase):
    def test_review_coverage_and_evidence(self):
        entries = {"A": ("Interpretive", "", "scope"), "B": ("Interpretive", "", "scope"),
                   "C": ("Obstruction", "II.test", "scope")}
        roles = classify(entries, "")
        basis = "A\tLaw\t-\tII.test\tproof\nB\tLaw\tA\tII.test\tproof"
        gap = "C\tReduction\tII.test\tscope"
        def run(b, g):
            return review_records(entries, roles, {"Ethica.Proofs.II.test": "ok"}, b, g)
        self.assertEqual(run(basis, gap)["B"]["canonical"], "A")
        for bad in ("", basis + "\n" + basis, basis.replace("A\tLaw\t-", "A\tLaw\tB"),
                    basis.replace("Law", "Tested"), basis.replace("proof", "wrong", 1)):
            with self.assertRaises(ValueError):
                run(bad, gap)
        for bad in ("", gap + "\n" + gap, gap.replace("test", "missing"),
                    gap.replace("Reduction", "Open"), gap.replace("scope", "")):
            with self.assertRaises(ValueError):
                run(basis, bad)

    def test_evidence_required(self):
        for bad in ("P\tIndependent", "P\tDerived\tI.proof", "P\tDerived\tI.other\tscope",
                    "P\tMaybe", "P\tOpen\nP\tOpen", "Q\tOpen", "P\tOpen\nQ\tOpen"):
            with self.subTest(row=bad), self.assertRaises(ValueError):
                inventory(bad, ["P"], {"Ethica.Proofs.I.proof": "checked"})

    def test_coverage_is_scoped(self):
        original = [dict(id="1.16c", inputs=[])]
        original.extend(dict(id=k, inputs=["1.16"]) for k in (*COVERAGE_ONLY, "2.3", "3.1"))
        rows = {r["id"]: r["inputs"] for r in scoped_readings(original)}
        self.assertEqual(rows["1.29"], ["1.16c"])
        self.assertEqual(rows["2.3"], ["1.16"])
        self.assertNotIn("3.1", rows)
        self.assertTrue(all(r["inputs"] == ["1.16"] for r in original[1:]))
        with self.assertRaises(ValueError):
            scoped_readings(original[1:])

    def test_explanation_and_source_are_separate(self):
        claims = {"P": ("Independent", "I.example", "scope"),
                  "Q": ("Interpretive", "", "choice")}
        roles = classify(claims, "P\tI.A7\t-\nQ\t-\torder")
        self.assertEqual(roles["P"], ("Text", "I.A7", []))
        self.assertEqual(roles["Q"], ("Commitment", "-", ["order"]))
        for bad in ("P\t-\tunknown", "R\t-\torder", "P\t-\tground",
                    "P\t-\torder\nP\t-\torder"):
            with self.assertRaises(ValueError):
                classify(claims, bad)
        for grade, scope in (("Open", "pending"), ("Interpretive", " ")):
            with self.assertRaises(ValueError):
                classify({"P": (grade, "", scope)}, "")

    def test_discharge_is_local(self):
        readings = [
            dict(id="1.1a", inputs=[], assumptions=["P"]),
            dict(id="1.1b", inputs=["1.1a"], assumptions=["Q"], supplied={"P": "witness"}),
            dict(id="1.1", inputs=["1.1b"], assumptions=[]),
        ]
        audit = dict(primary="primary", status="conditional", hypotheses=1,
                     layer="Unified Core", note="Scope")
        def page():
            return render([dict(id="1.1", audit=audit)], readings,
                          {"primary": "checked", "witness": "checked"}, "P\tOpen\nQ\tInterpretive")
        self.assertIn("| — | 1 | 0 |", page())
        readings[2]["inputs"].append("1.1a")
        self.assertIn("| — | 2 | 1 |", page())
        for bad in ({"P": "unverified"}, {"Q": "witness"}, {"Unknown": "witness"}):
            readings[1]["supplied"] = bad
            with self.assertRaises(ValueError):
                page()

    def test_shared_discharge_covers_every_input_at_this_use(self):
        readings = [
            dict(id="1.1a", inputs=[], assumptions=["P"]),
            dict(id="1.1b", inputs=[], assumptions=["P", "Q"]),
            dict(id="1.1", inputs=["1.1a", "1.1b"], assumptions=[], supplied={"P": "proof"}),
        ]
        audit = dict(primary="proof", status="conditional", hypotheses=1,
                     layer="Unified Core", note="Scope")
        page = render([dict(id="1.1", audit=audit)], readings, {"proof": "checked", "Ethica.Proofs.I.limit": "checked"},
                      "P\tOpen\nQ\tObstruction\tI.limit\tgap")
        self.assertIn("| — | 1 | 0 | 1 |", page)

    def test_shared_and_repeated_claims(self):
        readings = [
            dict(id="1.1a", inputs=[], assumptions=["P", "Q"]),
            dict(id="1.1b", inputs=["1.1a"], assumptions=["P"]),
            dict(id="1.1c", inputs=["1.1a"], assumptions=["R"]),
            dict(id="1.1", inputs=["1.1b", "1.1c"], assumptions=["Q"]),
            dict(id="1.1d", inputs=[], assumptions=["Unused"]),
        ]
        audit = dict(primary="Ethica.Proofs.I.p1", status="conditional",
                     hypotheses=1, layer="Unified Core", note="Scope")
        page = render([dict(id="1.1", audit=audit)], readings, {audit["primary"]: "checked"},
                      "P\tOpen\nQ\tDerived\tI.p1\tscope\nR\tInterpretive")
        self.assertIn("| [2](#premise-2) | 2 | 1 |", page)
        self.assertIn("[1](#premise-1), [3](#premise-3)", page)
        self.assertNotIn("Unused", page)


if __name__ == "__main__":
    unittest.main()
