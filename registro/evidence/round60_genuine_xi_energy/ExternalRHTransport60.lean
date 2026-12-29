import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith

namespace ATK.ZetaSimetria
def Z : Set ℂ := {s | riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}
end ATK.ZetaSimetria

namespace ATK.ForaDaLinha
open ATK.ZetaSimetria
def ZeroFora : Type := {ρ : ℂ // ρ ∈ Z ∧ ρ.re ≠ 1 / 2}

theorem external_rh_to_exact_producer (h : RiemannHypothesis) :
    IsEmpty ZeroFora := by
  refine ⟨fun ρ => ρ.2.2 ?_⟩
  have hz := ρ.2.1.1
  have hp := ρ.2.1.2.1
  have hl := ρ.2.1.2.2
  apply h ρ.1 hz
  · rintro ⟨n,hn⟩
    rw [hn] at hp
    simp at hp
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · intro he
    rw [he] at hl
    norm_num at hl

#print axioms external_rh_to_exact_producer
end ATK.ForaDaLinha
