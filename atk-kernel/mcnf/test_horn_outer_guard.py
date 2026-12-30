import importlib.util
import unittest
from pathlib import Path

p = Path(__file__).parent / "fechamento_equivalencia.py"
sp = importlib.util.spec_from_file_location("guarded", p)
g = importlib.util.module_from_spec(sp)
sp.loader.exec_module(g)

class OuterHornTest(unittest.TestCase):
    def test_simple(self):
        for s, expected in [
            ("P → Q", ("→", "P", "Q")),
            ("P ↔ Q", ("↔", "P", "Q")),
            ("(∀ x, P x) → Q", ("→", "(∀ x, P x)", "Q")),
            ("(P → Q) → R", ("→", "(P → Q)", "R")),
            ("(P ∧ Q) ↔ (R ∨ S)", ("↔", "(P ∧ Q)", "(R ∨ S)")),
        ]:
            with self.subTest(s=s):
                self.assertEqual(g.outer_horn_split(s), expected)

    def test_quantifier_guard(self):
        for s in [
            "¬ ∃ f : X → RI, Preserves f",
            "∃ f : ℂ → ℂ, P f",
            "∀ s : Fin 3 → Bool, Q s",
            "∀ x, P x → Q x",
            "∀ x, P x ↔ Q x",
            "P → ∀ x, Q x",
            "P ↔ ∃ x, Q x",
            "∀ᶠ e in 𝓝 0, P e → Q e",
        ]:
            with self.subTest(s=s):
                self.assertIsNone(g.outer_horn_split(s))

    def test_scope_and_associativity_guard(self):
        for s in [
            "P → Q → R",
            "P ↔ Q → R",
            "P → Q ↔ R",
            "P ↔ Q ↔ R",
            "let x := y; P x → Q x",
            "fun x => P x → Q x",
            "if P then Q → R else S",
            "match x with | y => P → Q",
            "(P → Q)",
            "(P → Q",
            "P",
        ]:
            with self.subTest(s=s):
                self.assertIsNone(g.outer_horn_split(s))

if __name__ == "__main__":
    unittest.main(verbosity=2)
