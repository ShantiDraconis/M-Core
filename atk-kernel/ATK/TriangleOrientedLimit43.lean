import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter Topology Set Real
namespace RiemannUnityZero

theorem abs_height_le_hypotenuse (h x : ℝ) :
    |h| ≤ sqrt (x ^ 2 + h ^ 2) := by
  rw [← sqrt_sq_eq_abs h]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

/-- Stronger than the historic positive-height statement: every nonzero height. -/
theorem hypotenuse_base_ratio_diverges_at_nonzero_height (h : ℝ) (hh : h ≠ 0) :
    Tendsto (fun x : ℝ => sqrt (x ^ 2 + h ^ 2) / x) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun x : ℝ => |h| * x⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (abs_pos.mpr hh)
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with x hx
  have hx' : 0 < x := mem_Ioi.mp hx
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (abs_height_le_hypotenuse h x) hx'.le

/-- Exact original signature. -/
theorem hypotenuse_base_ratio_diverges_at_zero (h : ℝ) (h_pos : h > 0) :
    Tendsto (fun x : ℝ => sqrt (x ^ 2 + h ^ 2) / x) (𝓝[>] 0) atTop :=
  hypotenuse_base_ratio_diverges_at_nonzero_height h h_pos.ne'

theorem hypotenuse_ratio_zero_height :
    Tendsto (fun x : ℝ => sqrt (x ^ 2 + (0:ℝ)^2) / x) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with x hx
  have hx' : 0 < x := mem_Ioi.mp hx
  simp [Real.sqrt_sq hx'.le, hx'.ne']

theorem hypotenuse_ratio_divergence_iff (h : ℝ) :
    Tendsto (fun x : ℝ => sqrt (x^2 + h^2)/x) (𝓝[>] 0) atTop ↔ h ≠ 0 := by
  constructor
  · intro ht he
    subst h
    exact not_tendsto_atTop_of_tendsto_nhds hypotenuse_ratio_zero_height ht
  · exact hypotenuse_base_ratio_diverges_at_nonzero_height h

theorem hypotenuse_approaches_height (h : ℝ) (h_pos : h > 0) :
    Tendsto (fun x : ℝ => sqrt (x ^ 2 + h ^ 2)) (𝓝 0) (𝓝 h) := by
  have ht : Tendsto (fun x : ℝ => x^2 + h^2) (𝓝 0) (𝓝 (h^2)) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using (hi.pow 2).add (tendsto_const_nhds (x := h^2))
  simpa [Function.comp_def, Real.sqrt_sq h_pos.le] using (continuous_sqrt.continuousAt (x := h^2)).tendsto.comp ht

theorem exact_quadratic_defect (h x : ℝ) (hh : 0 < h) (hx : x ≠ 0) :
    (sqrt (x^2+h^2)-h)/x^2 = 1/(sqrt (x^2+h^2)+h) := by
  have hden : 0 < sqrt (x^2+h^2)+h := by linarith [Real.sqrt_nonneg (x^2+h^2)]
  have hs := Real.sq_sqrt (show 0 ≤ x^2+h^2 by positivity)
  field_simp [hx,hden.ne']
  nlinarith

theorem quadratic_defect_limit (h : ℝ) (hh : 0 < h) :
    Tendsto (fun x : ℝ => (sqrt (x^2+h^2)-h)/x^2) (𝓝[≠] 0) (𝓝 (1/(2*h))) := by
  have ht : Tendsto (fun x : ℝ => sqrt (x^2+h^2)) (𝓝[≠] 0) (𝓝 h) :=
    (hypotenuse_approaches_height h hh).mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun x : ℝ => sqrt (x^2+h^2)+h) (𝓝[≠] 0) (𝓝 (2*h)) := by
    convert ht.add (tendsto_const_nhds (x := h)) using 1 <;> ring
  refine (tendsto_const_nhds.div hsum (by positivity : 2*h ≠ 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := {0}ᶜ)] with x hx
  exact (exact_quadratic_defect h x hh (by simpa using hx)).symm


/-- Exact Taylor remainder, without an asymptotic assumption. -/
theorem hypotenuse_taylor_remainder (h x : ℝ) (hh : 0 < h) :
    sqrt (x^2+h^2) - (h+x^2/(2*h)) =
      -(sqrt (x^2+h^2)-h)^2/(2*h) := by
  have hs := Real.sq_sqrt (show 0 ≤ x^2+h^2 by positivity)
  field_simp [hh.ne']
  nlinarith

theorem hypotenuse_height_difference_quadratic (h : ℝ) (h_pos : h > 0) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → sqrt (x^2+h^2)-h ≤ C*x^2 := by
  refine ⟨1/(2*h), by positivity, ?_⟩
  intro x _ _
  have he := hypotenuse_taylor_remainder h x h_pos
  have hnon : 0 ≤ (sqrt (x^2+h^2)-h)^2/(2*h) := by positivity
  rw [neg_div] at he
  have hmain : sqrt (x^2+h^2)-h ≤ x^2/(2*h) := by linarith
  calc
    _ ≤ x^2/(2*h) := hmain
    _ = 1/(2*h)*x^2 := by ring

theorem hypotenuse_taylor_quartic_bound (h x : ℝ) (hh : 0 < h) :
    |sqrt (x^2+h^2) - (h+x^2/(2*h))| ≤ x^4/(8*h^3) := by
  have hs := abs_height_le_hypotenuse h x
  rw [abs_of_pos hh] at hs
  have H := hypotenuse_taylor_remainder h x hh
  have hnon : 0 ≤ (sqrt (x^2+h^2)-h)^2/(2*h) := by positivity
  have H' := H
  rw [neg_div] at H'
  have hu : sqrt (x^2+h^2)-h ≤ x^2/(2*h) := by linarith
  have hl : 0 ≤ sqrt (x^2+h^2)-h := by linarith
  have hsq : (sqrt (x^2+h^2)-h)^2 ≤ (x^2/(2*h))^2 := by
    exact pow_le_pow_left₀ hl hu 2
  rw [H, neg_div, abs_neg, abs_of_nonneg hnon]
  calc
    (sqrt (x^2+h^2)-h)^2/(2*h) ≤ (x^2/(2*h))^2/(2*h) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    _ = x^4/(8*h^3) := by field_simp [hh.ne']; ring

/-- The original historical Taylor theorem, now with a certified explicit radius. -/
theorem hypotenuse_taylor_approximation (h : ℝ) (h_pos : h > 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, 0 < x → x < δ →
      |sqrt (x^2+h^2) - (h+x^2/(2*h))| < ε*x^2 := by
  intro ε hε
  refine ⟨Real.sqrt (8*h^3*ε), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro x hx hxδ
  have hs : x^2 < 8*h^3*ε := (Real.lt_sqrt hx.le).1 hxδ
  have hd : 0 < 8*h^3 := by positivity
  have hb : x^2/(8*h^3) < ε := (div_lt_iff₀ hd).2 (by simpa [mul_comm] using hs)
  calc
    _ ≤ x^4/(8*h^3) := hypotenuse_taylor_quartic_bound h x h_pos
    _ = (x^2/(8*h^3))*x^2 := by ring
    _ < ε*x^2 := mul_lt_mul_of_pos_right hb (by positivity)


/-- Original critical-height value from BasicDefinitions.lean. -/
noncomputable def criticalHeight : ℝ := 1/2

theorem criticalHeight_pos : 0 < criticalHeight := by norm_num [criticalHeight]

theorem critical_triangle_ratio_diverges :
    Tendsto (fun x : ℝ => sqrt (x^2+criticalHeight^2)/x) (𝓝[>] 0) atTop :=
  hypotenuse_base_ratio_diverges_at_zero criticalHeight criticalHeight_pos

theorem critical_triangle_defect_limit :
    Tendsto (fun x : ℝ => (sqrt (x^2+criticalHeight^2)-criticalHeight)/x^2)
      (𝓝[≠] 0) (𝓝 1) := by
  simpa [criticalHeight] using quadratic_defect_limit criticalHeight criticalHeight_pos

end RiemannUnityZero

#print axioms RiemannUnityZero.abs_height_le_hypotenuse
#print axioms RiemannUnityZero.hypotenuse_base_ratio_diverges_at_nonzero_height
#print axioms RiemannUnityZero.hypotenuse_base_ratio_diverges_at_zero
#print axioms RiemannUnityZero.hypotenuse_ratio_zero_height
#print axioms RiemannUnityZero.hypotenuse_ratio_divergence_iff
#print axioms RiemannUnityZero.hypotenuse_approaches_height
#print axioms RiemannUnityZero.exact_quadratic_defect
#print axioms RiemannUnityZero.quadratic_defect_limit

#print axioms RiemannUnityZero.hypotenuse_taylor_remainder
#print axioms RiemannUnityZero.hypotenuse_height_difference_quadratic
#print axioms RiemannUnityZero.hypotenuse_taylor_quartic_bound
#print axioms RiemannUnityZero.hypotenuse_taylor_approximation

#print axioms RiemannUnityZero.criticalHeight_pos
#print axioms RiemannUnityZero.critical_triangle_ratio_diverges
#print axioms RiemannUnityZero.critical_triangle_defect_limit
