import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Algebra.Polynomial.EraseLead

namespace ATK.BSDEllipticDivisionLeading
open Polynomial
variable {K : Type*} [Field K] [CharZero K] (W : WeierstrassCurve K)

theorem prePsi_exact_tail (n : ℕ) (hn : n ≠ 0) :
    W.preΨ' n = (W.preΨ' n).eraseLead +
      C ((if Even n then n / 2 else n : ℕ) : K) *
      X ^ ((n ^ 2 - if Even n then 4 else 1) / 2) := by
  have h : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow (W.preΨ' n)]
  rw [W.leadingCoeff_preΨ' h, W.natDegree_preΨ' h]

theorem psiSquare_exact_tail (n : ℤ) (hn : n ≠ 0) :
    W.ΨSq n = (W.ΨSq n).eraseLead +
      C ((n : K) ^ 2) * X ^ (n.natAbs ^ 2 - 1) := by
  have h : (n : K) ≠ 0 := Int.cast_ne_zero.mpr hn
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow (W.ΨSq n)]
  rw [W.leadingCoeff_ΨSq h, W.natDegree_ΨSq h]

theorem phi_exact_tail (n : ℤ) :
    W.Φ n = (W.Φ n).eraseLead + X ^ (n.natAbs ^ 2) := by
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow (W.Φ n)]
  rw [W.leadingCoeff_Φ, W.natDegree_Φ, C_1, one_mul]

theorem psiSquare_tail_support (n : ℤ) (hn : n ≠ 0) {k : ℕ}
    (hk : k ∈ (W.ΨSq n).eraseLead.support) :
    k < n.natAbs ^ 2 - 1 := by
  have h : (n : K) ≠ 0 := Int.cast_ne_zero.mpr hn
  simpa only [W.natDegree_ΨSq h] using lt_natDegree_of_mem_eraseLead_support hk

theorem phi_tail_support (n : ℤ) {k : ℕ}
    (hk : k ∈ (W.Φ n).eraseLead.support) :
    k < n.natAbs ^ 2 := by
  simpa only [W.natDegree_Φ] using lt_natDegree_of_mem_eraseLead_support hk

-- Every term of the retained polynomial tail has strictly smaller pole weight.
theorem phi_tail_weight (n : ℤ) {k : ℕ}
    (hk : k ∈ (W.Φ n).eraseLead.support) :
    2 * k < 2 * n.natAbs ^ 2 := by
  have := phi_tail_support W n hk
  omega

theorem psiSquare_tail_weight (n : ℤ) (hn : n ≠ 0) {k : ℕ}
    (hk : k ∈ (W.ΨSq n).eraseLead.support) :
    2 * k < 2 * (n.natAbs ^ 2 - 1) := by
  have := psiSquare_tail_support W n hn hk
  omega

theorem prePsi_weight (n : ℕ) (hn : 0 < n) :
    2 * ((n ^ 2 - if Even n then 4 else 1) / 2) +
      (if Even n then 3 else 0) = n ^ 2 - 1 := by
  rcases Nat.even_or_odd n with h | h
  · rw [if_pos h, if_pos h]
    obtain ⟨m, rfl⟩ := h
    have hm : 1 ≤ m := by omega
    have he : (m + m)^2 = 2 * (2 * m^2) := by ring
    rw [he]
    have hp : 1 ≤ m^2 := Nat.one_le_pow 2 m hm
    omega
  · have hh : ¬ Even n := by
      rintro ⟨l, hl⟩
      obtain ⟨m, hm⟩ := h
      omega
    rw [if_neg hh, if_neg hh]
    obtain ⟨m, rfl⟩ := h
    have he : (2*m+1)^2 = 2*(2*m^2+2*m)+1 := by ring
    rw [he]
    omega

#print axioms prePsi_weight
#print axioms prePsi_exact_tail
#print axioms psiSquare_exact_tail
#print axioms phi_exact_tail
#print axioms psiSquare_tail_support
#print axioms phi_tail_support
#print axioms phi_tail_weight
#print axioms psiSquare_tail_weight
end ATK.BSDEllipticDivisionLeading
