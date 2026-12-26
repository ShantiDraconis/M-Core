import ATK.D3Exact.ConcreteCells
open ATK.Conditional.Riemann MeasureTheory Set
namespace ExactD3
theorem intercept_periodic (n : ℕ) : intercept (n+6) = intercept n := by
  unfold intercept
  rw [Nat.add_mod n 6 2, Nat.add_mod n 6 3]
  simp [Nat.mod_mod]
theorem residual_cell_periodic (n : ℕ) (hn : 1 ≤ n) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    realResidual (((n+6 : ℕ) : ℝ)+u) = realResidual ((n:ℝ)+u) := by
  rw [realResidual_cell _ (by omega) hu hu1, realResidual_cell n hn hu hu1,intercept_periodic]
theorem residual_near_zero {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    realResidual t = (slope : ℝ)*t := by
  have hchi : chi t⁻¹ = 0 := by
    unfold chi
    apply Set.indicator_of_notMem
    intro h
    have hi : 1 < t⁻¹ := (one_lt_inv₀ ht).2 ht1
    exact (not_lt_of_ge h.2) hi
  unfold realResidual
  rw [hchi, Fin.sum_univ_three]
  norm_num [coeff]
  rw [rho_inverse 1 (by decide) ht, rho_inverse 2 (by decide) ht, rho_inverse 3 (by decide) ht]
  norm_num
  have h1 : 0 ≤ t/1 ∧ t/1 < 1 := by constructor <;> linarith
  have h2 : 0 ≤ t/2 ∧ t/2 < 1 := by constructor <;> linarith
  have h3 : 0 ≤ t/3 ∧ t/3 < 1 := by constructor <;> linarith
  rw [Int.fract_eq_self.mpr ⟨ht.le,ht1⟩, Int.fract_eq_self.mpr h2, Int.fract_eq_self.mpr h3]
  simp [slope, Rat.cast_neg, Rat.cast_add,Rat.cast_div]
  ring
theorem near_integrand_constant {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    realResidual t ^2 / t^2 = (slope : ℝ)^2 := by
  rw [residual_near_zero ht ht1]
  field_simp
#print axioms intercept_periodic
#print axioms residual_cell_periodic
#print axioms near_integrand_constant
end ExactD3
