import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace ATK.CompressionWitness

theorem exact_gap (D n m h e δ r : ℝ) :
    D * (h - 3 * e) - (n * (h - m * r + e) + 2 * δ) =
    n * m * r - ((3 * D + n) * e + 2 * δ - (D - n) * h) := by ring

theorem local_exclusion {ι : Type*} (L U : ι → ℝ) (r : ℝ)
    (witness : 0 < r → ∃ i, L i ≤ U i ∧ U i < L i) :
    r ≤ 0 := by
  by_contra H
  obtain ⟨i, hle, hlt⟩ := witness (lt_of_not_ge H)
  exact (not_lt_of_ge hle) hlt

theorem transport {Q : Prop} (r : ℝ)
    (obstruction : ¬ Q → 0 < r) (closed : r ≤ 0) : Q := by
  by_contra h
  exact (not_lt_of_ge closed) (obstruction h)

end ATK.CompressionWitness
#print axioms ATK.CompressionWitness.exact_gap
#print axioms ATK.CompressionWitness.local_exclusion
#print axioms ATK.CompressionWitness.transport
