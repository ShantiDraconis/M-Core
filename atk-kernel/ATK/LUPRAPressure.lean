import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nonnegative adaptive pressure is a priority heuristic, not a
mathematical proof or authorization to spend. The cost dimension is
handled by the independent operational budget, not this pressure. -/
noncomputable section
open Finset
namespace ATK.LUPRAPressure

def pressure (w r τ f d : ℝ) : ℝ :=
  w*r*(1+Real.log (1+τ)+Real.log (1+f)+Real.log (1+d))

theorem log_product_form (w r τ f d : ℝ) (hτ : 0 ≤ τ) (hf : 0 ≤ f) (hd : 0 ≤ d) :
    pressure w r τ f d =
      w*r*(1+Real.log ((1+τ)*(1+f)*(1+d))) := by
  unfold pressure
  rw [Real.log_mul (by positivity : (1+τ)*(1+f) ≠ 0) (by positivity : 1+d ≠ 0),
      Real.log_mul (by positivity : 1+τ ≠ 0) (by positivity : 1+f ≠ 0)]
  ring

theorem factor_pos (τ f d : ℝ) (hτ : 0 ≤ τ) (hf : 0 ≤ f) (hd : 0 ≤ d) :
    0 < 1+Real.log (1+τ)+Real.log (1+f)+Real.log (1+d) := by
  have h0 := Real.log_nonneg (show 1 ≤ 1+τ by linarith)
  have h1 := Real.log_nonneg (show 1 ≤ 1+f by linarith)
  have h2 := Real.log_nonneg (show 1 ≤ 1+d by linarith)
  linarith

theorem pressure_nonneg (w r τ f d : ℝ)
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hτ : 0 ≤ τ) (hf : 0 ≤ f) (hd : 0 ≤ d) :
    0 ≤ pressure w r τ f d := by
  unfold pressure
  exact mul_nonneg (mul_nonneg hw hr) (factor_pos τ f d hτ hf hd).le

theorem pressure_deriv_stagnation (w r τ f d : ℝ) (hτ : 0 ≤ τ) :
    HasDerivAt (fun t => pressure w r t f d) (w*r/(1+τ)) τ := by
  have h := ((hasDerivAt_const τ (1:ℝ)).add (hasDerivAt_id τ)).log
    (by positivity : 1+τ ≠ 0)
  change HasDerivAt (fun t : ℝ => Real.log (1+t)) ((0+1)/(1+τ)) τ at h
  have h' := (((h.const_add 1).add_const (Real.log (1+f))).add_const (Real.log (1+d))).const_mul (w*r)
  convert h' using 1
  · rfl
  · ring

theorem pressure_strict_stagnation (w r τ₁ τ₂ f d : ℝ)
    (hw : 0 < w) (hr : 0 < r) (h₁ : 0 ≤ τ₁) (h : τ₁ < τ₂) :
    pressure w r τ₁ f d < pressure w r τ₂ f d := by
  have hlog : Real.log (1+τ₁) < Real.log (1+τ₂) :=
    Real.strictMonoOn_log (by change 0 < 1+τ₁; linarith)
      (by change 0 < 1+τ₂; linarith) (by linarith)
  unfold pressure
  apply mul_lt_mul_of_pos_left _ (mul_pos hw hr)
  linarith

theorem pressure_zero_iff (w r τ f d : ℝ)
    (hw : 0 < w) (hτ : 0 ≤ τ) (hf : 0 ≤ f) (hd : 0 ≤ d) :
    pressure w r τ f d = 0 ↔ r = 0 := by
  unfold pressure
  constructor
  · intro h
    have hp := factor_pos τ f d hτ hf hd
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp.ne')).resolve_left hw.ne'
  · intro h
    simp [h]

theorem global_zero_iff {ι : Type*} (s : Finset ι)
    (w r τ f d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hτ : ∀ i ∈ s, 0 ≤ τ i) (hf : ∀ i ∈ s, 0 ≤ f i) (hd : ∀ i ∈ s, 0 ≤ d i) :
    (∑ i ∈ s, pressure (w i) (r i) (τ i) (f i) (d i)) = 0 ↔
      ∀ i ∈ s, r i = 0 := by
  constructor
  · intro h i hi
    have hnon : ∀ j ∈ s, 0 ≤ pressure (w j) (r j) (τ j) (f j) (d j) :=
      fun j hj => pressure_nonneg _ _ _ _ _ (hw j hj).le (hr j hj) (hτ j hj) (hf j hj) (hd j hj)
    have hle := Finset.single_le_sum (f := fun j => pressure (w j) (r j) (τ j) (f j) (d j)) hnon hi
    have hzero : pressure (w i) (r i) (τ i) (f i) (d i) = 0 := by
      linarith [hnon i hi]
    exact (pressure_zero_iff _ _ _ _ _ (hw i hi) (hτ i hi) (hf i hi) (hd i hi)).mp hzero
  · intro h
    apply Finset.sum_eq_zero
    intro i hi
    exact (pressure_zero_iff _ _ _ _ _ (hw i hi) (hτ i hi) (hf i hi) (hd i hi)).mpr (h i hi)

end ATK.LUPRAPressure
#print axioms ATK.LUPRAPressure.log_product_form
#print axioms ATK.LUPRAPressure.factor_pos
#print axioms ATK.LUPRAPressure.pressure_nonneg
#print axioms ATK.LUPRAPressure.pressure_deriv_stagnation
#print axioms ATK.LUPRAPressure.pressure_strict_stagnation
#print axioms ATK.LUPRAPressure.pressure_zero_iff
#print axioms ATK.LUPRAPressure.global_zero_iff
