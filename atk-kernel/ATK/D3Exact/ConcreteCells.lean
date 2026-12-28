import ATK.D3Exact.DirectArithmetic
import ATK.D3Exact.ChordAnalytic
import ATK.BaezDuarteBridge
import ATK.RiemannConcrete
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Algebra.Order.Floor.Ring

namespace ExactD3
open ATK.Conditional.Riemann MeasureTheory Set
open scoped BigOperators
def coeff (i : Fin 3) : ℝ := if i.val = 0 then (c1 : ℝ) else if i.val = 1 then (c2 : ℝ) else (c3 : ℝ)
noncomputable def realResidual (t : ℝ) : ℝ :=
  chi t⁻¹ - ∑ k : Fin 3, coeff k * rho (k.val+1) t⁻¹

theorem rho_inverse (k : ℕ) {t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    rho k t⁻¹ = Int.fract (t/k) := by
  unfold rho
  congr 1
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem frac_cell (n k : ℕ) (hk : 0 < k) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    Int.fract (((n : ℝ)+u)/k) = ((n % k : ℕ) : ℝ)/k + u/k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : ((n % k : ℕ) : ℝ) < k := by exact_mod_cast Nat.mod_lt n hk
  have hm1 : ((n % k : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt n hk)
  have hsplit : (n : ℝ) = (k : ℝ)*(n/k : ℕ)+(n%k : ℕ) := by
    exact_mod_cast (Nat.mod_add_div n k).symm.trans (by rw [add_comm])
  apply Int.fract_eq_iff.mpr
  refine ⟨by positivity, ?_, ⟨((n/k : ℕ) : ℤ), ?_⟩⟩
  · rw [← add_div]
    exact (div_lt_one hk').mpr (by linarith)
  · norm_cast
    push_cast
    field_simp
    linarith

theorem realResidual_cell (n : ℕ) (hn : 1 ≤ n) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    realResidual ((n : ℝ)+u) = (intercept n : ℝ) + (slope : ℝ)*u := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < (n:ℝ)+u := by linarith
  have hchi : chi ((n:ℝ)+u)⁻¹ = 1 := by
    apply Set.indicator_of_mem
    exact ⟨inv_pos.mpr ht, inv_le_one_of_one_le₀ (by linarith)⟩
  unfold realResidual
  rw [hchi, Fin.sum_univ_three]
  norm_num [coeff]
  rw [rho_inverse 1 (by decide) ht, rho_inverse 2 (by decide) ht, rho_inverse 3 (by decide) ht]
  rw [frac_cell n 1 (by decide) hu hu1, frac_cell n 2 (by decide) hu hu1, frac_cell n 3 (by decide) hu hu1]
  simp [Nat.mod_one, intercept, slope, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_neg]
  ring

theorem transformed_residual :
    residualSq 3 coeff = ∫ t in Ioi (0:ℝ), realResidual t ^ 2 / t^2 := by
  unfold residualSq
  rw [← integral_comp_rpow_Ioi _ (show (-1:ℝ) ≠ 0 by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  norm_num [realResidual, smul_eq_mul, Real.rpow_neg_one, Real.rpow_neg_natCast] 
  ring

#print axioms frac_cell
#print axioms realResidual_cell
#print axioms transformed_residual
end ExactD3

