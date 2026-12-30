import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace ATK.MultiscaleSpectralTangent

theorem log_tangent {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    Real.log x - Real.log y ≤ (x-y)/y := by
  rw [← Real.log_div hx.ne' hy.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  convert h using 1
  field_simp

noncomputable def logResidual {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (n : ι → ℕ) (δ t : ℝ) : ℝ :=
  (∑ j ∈ S, (n j : ℝ)*Real.log (1+a j*t)) - δ*t

noncomputable def slope {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (n : ι → ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ S, (n j : ℝ)*a j/(1+a j*u)

theorem tangent {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (n : ι → ℕ) (δ : ℝ)
    (ha : ∀ j ∈ S, 0 ≤ a j) {t u : ℝ} (ht : 0≤t) (hu : 0≤u) :
    logResidual S a n δ t - logResidual S a n δ u ≤
      (t-u)*(slope S a n u-δ) := by
  have hterm (j : ι) (hj : j∈S) :
      (n j : ℝ)*(Real.log (1+a j*t)-Real.log (1+a j*u)) ≤
        (t-u)*((n j : ℝ)*a j/(1+a j*u)) := by
    have hx : 0 < 1+a j*t := by positivity [ha j hj]
    have hy : 0 < 1+a j*u := by positivity [ha j hj]
    have h := mul_le_mul_of_nonneg_left (log_tangent hx hy) (Nat.cast_nonneg (n j))
    convert h using 1
    ring
  unfold logResidual slope
  calc
    _ = (∑ j ∈ S, (n j : ℝ)*(Real.log (1+a j*t)-Real.log (1+a j*u))) - δ*(t-u) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    _ ≤ (∑ j ∈ S, (t-u)*((n j : ℝ)*a j/(1+a j*u))) - δ*(t-u) :=
      sub_le_sub_right (Finset.sum_le_sum hterm) _
    _ = _ := by rw [← Finset.mul_sum]; ring

noncomputable def residual {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (n : ι → ℕ) (δ t : ℝ) : ℝ :=
  (∏ j ∈ S, (1+a j*t)^n j)*Real.exp (-δ*t)

theorem residual_eq_exp_log {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (n : ι → ℕ) (δ t : ℝ) (ha : ∀ j ∈ S, 0≤a j) (ht : 0≤t) :
    residual S a n δ t = Real.exp (logResidual S a n δ t) := by
  unfold residual logResidual
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_sum, neg_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Real.exp_nat_mul, Real.exp_log (by positivity [ha j hj])]

theorem maximum_of_stationary {ι : Type*} (S : Finset ι) (a : ι → ℝ) (n : ι → ℕ)
    (δ : ℝ) (ha : ∀ j ∈ S,0≤a j) {u : ℝ} (hu : 0≤u)
    (hstat : slope S a n u = δ) :
    ∀ t : ℝ, 0≤t → residual S a n δ t ≤ residual S a n δ u := by
  intro t ht
  rw [residual_eq_exp_log S a n δ t ha ht,residual_eq_exp_log S a n δ u ha hu,Real.exp_le_exp]
  have h := tangent S a n δ ha ht hu
  rw [hstat, sub_self, mul_zero] at h
  linarith

theorem boundary_maximum {ι : Type*} (S : Finset ι) (a : ι → ℝ) (n : ι → ℕ)
    (δ : ℝ) (ha : ∀ j ∈ S,0≤a j) (h : slope S a n 0 ≤ δ) :
    ∀ t : ℝ,0≤t → residual S a n δ t ≤ 1 := by
  intro t ht
  rw [residual_eq_exp_log S a n δ t ha ht, ← Real.exp_zero, Real.exp_le_exp]
  have htang := tangent S a n δ ha ht (le_refl 0)
  have hz : logResidual S a n δ 0 = 0 := by simp [logResidual]
  rw [hz, sub_zero, sub_zero] at htang
  exact htang.trans (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr h))

#print axioms log_tangent
#print axioms tangent
#print axioms residual_eq_exp_log
#print axioms maximum_of_stationary
#print axioms boundary_maximum
end ATK.MultiscaleSpectralTangent
