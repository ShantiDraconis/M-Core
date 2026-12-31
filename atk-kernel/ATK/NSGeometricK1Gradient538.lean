import ATK.NSAngularDensityMonotone538

set_option autoImplicit false
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace
namespace ATK.NSGeometricK1Gradient538
open ATK.LigacaoNS (E3 e)
open ATK.NSAngularDensityMonotone538

noncomputable def normalizedDirection (ε : ℝ) (ω : E3→E3) (x : E3) : E3 :=
  (Real.sqrt (‖ω x‖^2+ε^2))⁻¹ • ω x

noncomputable def angularGradientDensity (ε : ℝ) (ω : E3→E3) (x : E3) : ℝ :=
  ∑ j : Fin 3, density ε (ω x) (fderiv ℝ ω x (e j))

noncomputable def physicalPalinstrophyDensity (ω : E3→E3) (x : E3) : ℝ :=
  ∑ j : Fin 3, ‖fderiv ℝ ω x (e j)‖^2

/-- Exact coordinate directional derivatives, derived from the actual
Fréchet derivative of the vorticity field, not independent fake inputs. -/
theorem normalized_gradient_weighted_eq (ε : ℝ) (hε : 0<ε)
    (ω : E3→E3) (x : E3) (hω : DifferentiableAt ℝ ω x) :
    angularGradientDensity ε ω x =
      (‖ω x‖^2+ε^2)*∑ j : Fin 3, ‖fderiv ℝ (normalizedDirection ε ω) x (e j)‖^2 := by
  have hn : DifferentiableAt ℝ (normalizedDirection ε ω) x := by
    unfold normalizedDirection
    have hD : ‖ω x‖^2+ε^2 ≠ 0 := by positivity
    have hd := ((hω.hasFDerivAt.norm_sq.add_const (ε^2)).sqrt hD).differentiableAt
    have hS : Real.sqrt (‖ω x‖^2+ε^2) ≠ 0 := by positivity
    exact (hd.inv hS).smul hω
  unfold angularGradientDensity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let l := fun t : ℝ => x+t • e j
  have hl : HasDerivAt l (e j) 0 := by
    dsimp [l]
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (e j)).const_add x
  have hl0 : l 0 = x := by simp [l]
  have h1 := hω.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl hl0.symm
  have h2 := hn.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl hl0.symm
  have hw := weighted_normalized_curve_deriv_eq (ω ∘ l)
    (fderiv ℝ ω x (e j)) hε h1
  have hfun : (fun q => (Real.sqrt (‖(ω ∘ l) q‖^2+ε^2))⁻¹ • (ω ∘ l) q) =
      normalizedDirection ε ω ∘ l := rfl
  rw [hfun,h2.deriv] at hw
  simpa only [Function.comp_apply,hl0] using hw.symm

theorem angularGradientDensity_nonneg (ε : ℝ) (ω : E3→E3) (x : E3) :
    0 ≤ angularGradientDensity ε ω x := by
  unfold angularGradientDensity
  exact Finset.sum_nonneg fun _ _ => density_nonneg _ _ _

theorem angularGradientDensity_le (ε : ℝ) (ω : E3→E3) (x : E3) :
    angularGradientDensity ε ω x ≤ physicalPalinstrophyDensity ω x := by
  unfold angularGradientDensity physicalPalinstrophyDensity
  exact Finset.sum_le_sum fun _ _ => density_le_palinstrophy _ _ _

/-- Summing actual spatial derivatives preserves the exact monotone
regularization order component by component. -/
theorem angularGradientDensity_mono_sq (ε δ : ℝ) (ω : E3→E3) (x : E3)
    (h : ε^2≤δ^2) : angularGradientDensity ε ω x ≤ angularGradientDensity δ ω x := by
  unfold angularGradientDensity
  exact Finset.sum_le_sum (fun j _ => density_mono_sq ε δ _ _ h)

/-- Genuine full gradient K1 limit on each fixed C¹ physical vorticity
field whose palinstrophy is integrable. All three coordinate derivatives
and the zero fiber are retained. Higher uniform estimates in time are not
assumed or asserted. -/
theorem integrated_angularGradient_tendsto (μ : Measure E3) (ω : E3→E3)
    (hω : ContDiff ℝ 1 ω)
    (hPal : Integrable (physicalPalinstrophyDensity ω) μ)
    (eps : ℕ→ℝ) (hε : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, angularGradientDensity (eps n) ω x ∂μ) atTop
      (𝓝 (∫ x, angularGradientDensity 0 ω x ∂μ)) := by
  have hc : Continuous (fderiv ℝ ω) := hω.continuous_fderiv one_ne_zero
  have hc' (j : Fin 3) : Continuous (fun x => fderiv ℝ ω x (e j)) := by
    exact (ContinuousLinearMap.apply ℝ E3 (e j)).continuous.comp hc
  apply tendsto_integral_filter_of_dominated_convergence (physicalPalinstrophyDensity ω)
  · filter_upwards [] with n
    apply Measurable.aestronglyMeasurable
    unfold angularGradientDensity density weightedResidual
    have hωm := hω.continuous.measurable
    have hwm (j : Fin 3) := (hc' j).measurable
    fun_prop
  · filter_upwards [] with n
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (angularGradientDensity_nonneg _ _ _)]
    exact angularGradientDensity_le _ _ _
  · exact hPal
  · filter_upwards [] with x
    unfold angularGradientDensity
    exact tendsto_finsetSum Finset.univ fun j _ => density_tendsto_zero
      (ω x) (fderiv ℝ ω x (e j)) eps hε

#print axioms angularGradientDensity_mono_sq
#print axioms normalized_gradient_weighted_eq
#print axioms angularGradientDensity_nonneg
#print axioms angularGradientDensity_le
#print axioms integrated_angularGradient_tendsto
end ATK.NSGeometricK1Gradient538
