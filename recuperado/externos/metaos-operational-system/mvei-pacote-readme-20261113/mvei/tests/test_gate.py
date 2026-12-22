"""Portão de provas: aceita prova real, recusa todas as falsificações."""

import unittest

from mvei import catalog
from mvei import proof_gate as gate
from mvei.claims import Registry

K3 = catalog.CLAIMS["K3.terceiro_excluido_falha"]["formal"]
FOUR = catalog.CLAIMS["FOUR.sem_explosao"]["formal"]
STMT = "¬ ∀ a : K3, K3.or a (K3.not a) = K3.t"
REAL = f"theorem p : {STMT} := by\n  intro h\n  exact absurd (h .u) (by decide)"


class TestScreening(unittest.TestCase):
    def test_screen_blocks_code_execution_and_cheats(self):
        for src in ("#eval 1", "def f : IO Unit := pure ()", "axiom x : False", "theorem t : True := sorry",
                    "macro \"x\" : term => `(1)", "notation \"¬\" p => True", "import Mathlib",
                    "theorem t : True := by native_decide", "unsafe def f := 1", "run_cmd pure ()",
                    "namespace X"):
            self.assertTrue(gate.screen(src), src)
        self.assertFalse(gate.screen(REAL))

    def test_needs_formal_statement(self):
        c = gate.check("P=NP", None, "theorem t : True := trivial", "t")
        self.assertFalse(c["accepted"])
        self.assertIn("só pode ser assumida", c["reasons"][0])

    def test_mathlib_statement_needs_project(self):
        c = gate.check("RH", catalog.CLAIMS["RH"]["formal"], "theorem rh : RiemannHypothesis := by\n  exact x", "rh")
        self.assertFalse(c["accepted"])
        self.assertIn("lake-dir", c["reasons"][0])

    def test_audit(self):
        text = "-- sorry no comentário\n/- axiom a : False -/\ntheorem a : True := sorry\naxiom b : False\n"
        found = gate.audit_source(text)
        self.assertEqual([(n, label) for n, label, _ in found], [(3, "sorry"), (4, "axioma declarado")])


@unittest.skipUnless(gate.find_lean(), "Lean não instalado")
class TestKernel(unittest.TestCase):
    def test_real_proof_accepted(self):
        c = gate.check("K3.terceiro_excluido_falha", K3, REAL, "p")
        self.assertTrue(c["accepted"], c["reasons"])
        self.assertEqual(c["axioms"], [])
        self.assertEqual(len(c["source_sha256"]), 64)

    def test_classical_axioms_allowed(self):
        src = f"theorem p : {STMT} := by\n  intro h\n  have := Classical.em True\n  exact absurd (h .u) (by decide)"
        c = gate.check("K3.terceiro_excluido_falha", K3, src, "p")
        self.assertTrue(c["accepted"], c["reasons"])

    def test_wrong_statement_rejected(self):
        c = gate.check("K3.terceiro_excluido_falha", K3, "theorem p : True := trivial", "p")
        self.assertFalse(c["accepted"])

    def test_keyword_soup_rejected(self):
        src = f"-- QED rfl exact\ntheorem p : {STMT} := by\n  exact rfl"
        c = gate.check("K3.terceiro_excluido_falha", K3, src, "p")
        self.assertFalse(c["accepted"])

    def test_refutation_polarity(self):
        # o teorema prova a afirmação, não a negação: como refutação, deve falhar
        c = gate.check("K3.terceiro_excluido_falha", K3, REAL, "p", polarity=False)
        self.assertFalse(c["accepted"])

    def test_certificate_changes_state(self):
        reg = Registry()
        self.assertTrue(reg.value("FOUR.sem_explosao")[0].is_omega)
        src = ("theorem q : ¬ ∀ a c : FOUR, FOUR.designated (FOUR.and a (FOUR.not a)) = true → "
               "FOUR.designated c = true := FOUR.no_explosion")
        c = gate.check("FOUR.sem_explosao", FOUR, src, "q")
        self.assertTrue(c["accepted"], c["reasons"])
        reg.add_certificate("FOUR.sem_explosao", True, c)
        v, sup = reg.value("FOUR.sem_explosao")
        self.assertTrue(v.is_true)
        self.assertTrue(any(s.startswith("kernel:") for s in sup))


if __name__ == "__main__":
    unittest.main()
