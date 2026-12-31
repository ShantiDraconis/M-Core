import ATK.LigacaoNS
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Native geometric K1 density: for the regularized direction
ξ_ε = ω/sqrt(|ω|²+ε²), the correctly weighted directional derivative
is an orthogonal-projection residual in the ε→0 branch, with the
zero-vorticity fiber retained separately. No division by a limit zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace
namespace ATK.NSAngularDensityMonotone538
open ATK.LigacaoNS (E3)

noncomputable def weightedResidual (ε : ℝ) (a w : E3) : E3 :=
  w - (⟪a,w⟫_ℝ / (‖a‖^2+ε^2)) • a

noncomputable def density (ε : ℝ) (a w : E3) : ℝ :=
  ‖weightedResidual ε a w‖^2

theorem density_nonneg (ε : ℝ) (a w : E3) : 0≤density ε a w := by
  unfold density
  positivity

/-- Exact zero-vorticity fiber: the weighted density retains the full
directional derivative, not a discarded directional limit. -/
theorem density_zero_vorticity (ε : ℝ) (w : E3) :
    density ε 0 w = ‖w‖^2 := by simp [density,weightedResidual]

theorem density_expansion (ε : ℝ) (a w : E3)
    (hD : ‖a‖^2+ε^2 ≠ 0) :
    density ε a w =
      ‖w‖^2-(‖a‖^2+2*ε^2)*⟪a,w⟫_ℝ^2/(‖a‖^2+ε^2)^2 := by
  unfold density weightedResidual
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm w a,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp [hD]
  <;> ring

/-- Weighted regularized direction budget under the exact normalization,
including ε=0 and the separately retained zero-vorticity fiber. -/
theorem density_le_palinstrophy (ε : ℝ) (a w : E3) :
    density ε a w ≤ ‖w‖^2 := by
  by_cases hz : a=0
  · subst a
    exact (density_zero_vorticity ε w).le
  · rw [density_expansion ε a w (by positivity [norm_pos_iff.mpr hz])]
    have : 0 ≤ (‖a‖^2+2*ε^2)*⟪a,w⟫_ℝ^2/(‖a‖^2+ε^2)^2 := by positivity
    linarith

/-- Exact retained positive correction to the zero-regularization residual.
The base vector may be zero only in the separately handled fiber. -/
theorem density_zero_gap (ε : ℝ) (a w : E3) (ha : a≠0) :
    density ε a w = density 0 a w +
      (ε^2/(‖a‖^2+ε^2))^2*⟪a,w⟫_ℝ^2/‖a‖^2 := by
  have hn : 0<‖a‖ := norm_pos_iff.mpr ha
  have hd : 0<‖a‖^2+ε^2 := by positivity
  have hd0 : ‖a‖^2+(0:ℝ)^2 ≠ 0 := by positivity
  rw [density_expansion ε a w hd.ne',density_expansion 0 a w hd0]
  norm_num
  field_simp [hn.ne',hd.ne']
  <;> ring

/-- The full normalized angular residual is monotonically ordered by the
squared regularization, with the exact zero-vorticity fiber unchanged. -/
theorem density_mono_sq (ε δ : ℝ) (a w : E3) (h : ε^2≤δ^2) :
    density ε a w ≤ density δ a w := by
  by_cases ha : a=0
  · subst a
    simp only [density_zero_vorticity]
    exact le_rfl
  · rw [density_zero_gap ε a w ha,density_zero_gap δ a w ha]
    have hn : 0<‖a‖ := norm_pos_iff.mpr ha
    have hε : 0<‖a‖^2+ε^2 := by positivity
    have hδ : 0<‖a‖^2+δ^2 := by positivity
    have hratio : ε^2/(‖a‖^2+ε^2) ≤ δ^2/(‖a‖^2+δ^2) := by
      apply (div_le_div_iff₀ hε hδ).mpr
      have hh := mul_le_mul_of_nonneg_left h (sq_nonneg ‖a‖)
      nlinarith only [hh]
    have hs := pow_le_pow_left₀ (show 0≤ε^2/(‖a‖^2+ε^2) by positivity) hratio 2
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (sq_nonneg (⟪a,w⟫_ℝ))) (sq_nonneg ‖a‖)) _

/-- Differentiating the actual regularized direction along any differentiable
vorticity curve. Its weighted derivative is exactly the residual above. -/
theorem normalized_curve_deriv (z : ℝ → E3) (w : E3) {t ε : ℝ}
    (hε : 0<ε) (hz : HasDerivAt z w t) :
    HasDerivAt (fun q => (Real.sqrt (‖z q‖^2+ε^2))⁻¹ • z q)
      ((Real.sqrt (‖z t‖^2+ε^2))⁻¹ • weightedResidual ε (z t) w) t := by
  let R := Real.sqrt (‖z t‖^2+ε^2)
  have hD : 0 < ‖z t‖^2+ε^2 := by positivity
  have hR : 0<R := Real.sqrt_pos.mpr hD
  have hR2 : R^2=‖z t‖^2+ε^2 := Real.sq_sqrt hD.le
  have hh := ((((hz.norm_sq).add_const (ε^2)).sqrt hD.ne').inv hR.ne').smul hz
  change HasDerivAt (fun q => (Real.sqrt (‖z q‖^2+ε^2))⁻¹ • z q)
    (R⁻¹ • w + (-(2*⟪z t,w⟫_ℝ/(2*R))/R^2) • z t) t at hh
  convert hh using 1
  unfold weightedResidual
  rw [← hR2,Real.sqrt_sq hR.le,smul_sub,smul_smul,sub_eq_add_neg,← neg_smul]
  congr 1
  field_simp [hR.ne']
  <;> ring

/-- Actual normalized-direction derivative, with the amplitude weight
kept explicitly rather than trying to bound the unweighted gradient. -/
theorem weighted_normalized_curve_deriv_eq (z : ℝ→E3) (w : E3) {t ε : ℝ}
    (hε : 0<ε) (hz : HasDerivAt z w t) :
    (‖z t‖^2+ε^2) *
      ‖deriv (fun q => (Real.sqrt (‖z q‖^2+ε^2))⁻¹ • z q) t‖^2 =
      density ε (z t) w := by
  rw [(normalized_curve_deriv z w hε hz).deriv]
  let R := Real.sqrt (‖z t‖^2+ε^2)
  have hD : 0<‖z t‖^2+ε^2 := by positivity
  have hR : 0<R := Real.sqrt_pos.mpr hD
  have hR2 : R^2=‖z t‖^2+ε^2 := Real.sq_sqrt hD.le
  change (‖z t‖^2+ε^2)*‖R⁻¹ • weightedResidual ε (z t) w‖^2 = _
  rw [← hR2,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤R⁻¹),mul_pow]
  unfold density
  field_simp [hR.ne']

/-- Pointwise limit at ε=0: nonzero-vorticity fibers converge to the
orthogonal residual, zero fibers are constant by the separate identity. -/
theorem density_tendsto_zero (a w : E3) (eps : ℕ→ℝ)
    (hε : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun n => density (eps n) a w) atTop (𝓝 (density 0 a w)) := by
  by_cases hz : a=0
  · subst a
    simp only [density_zero_vorticity]
    exact tendsto_const_nhds
  · have hd : ‖a‖^2+(0:ℝ)^2 ≠ 0 := by positivity [norm_pos_iff.mpr hz]
    have hden : ContinuousAt (fun e : ℝ => ‖a‖^2+e^2) 0 := by fun_prop
    have hquot : ContinuousAt (fun e : ℝ => ⟪a,w⟫_ℝ/(‖a‖^2+e^2)) 0 :=
      continuousAt_const.div hden hd
    have hc : ContinuousAt (fun e : ℝ => density e a w) 0 := by
      unfold density weightedResidual
      exact ((continuousAt_const.sub (hquot.smul continuousAt_const)).norm.pow 2)
    exact hc.tendsto.comp hε

/-- Dominated convergence supplies equality of actual integrated densities,
stronger than the required lower semicontinuity on every admissible slice. -/
theorem integrated_density_tendsto (μ : Measure E3) (a w : E3→E3)
    (ha : Measurable a) (hw : Measurable w)
    (hSq : Integrable (fun x => ‖w x‖^2) μ)
    (eps : ℕ→ℝ) (hε : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, density (eps n) (a x) (w x) ∂μ) atTop
      (𝓝 (∫ x, density 0 (a x) (w x) ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖w x‖^2)
  · filter_upwards [] with n
    apply Measurable.aestronglyMeasurable
    unfold density weightedResidual
    fun_prop
  · filter_upwards [] with n
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (density_nonneg _ _ _)]
    exact density_le_palinstrophy _ _ _
  · exact hSq
  · filter_upwards [] with x
    exact density_tendsto_zero (a x) (w x) eps hε

#print axioms density_zero_gap
#print axioms density_mono_sq
#print axioms density_zero_vorticity
#print axioms density_expansion
#print axioms density_le_palinstrophy
#print axioms normalized_curve_deriv
#print axioms weighted_normalized_curve_deriv_eq
#print axioms density_tendsto_zero
#print axioms integrated_density_tendsto
end ATK.NSAngularDensityMonotone538
