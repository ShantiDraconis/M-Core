import ATK.YMMovingTimeLeakage20261231
import Mathlib.Analysis.SpecificLimits.Basic

/-! Moving-time spectral tests directly control pointwise continuum connected
correlations, without having to construct a weakly convergent family of
probability measures or identify a continuum spectral measure first. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
namespace ATK.YMPointwiseDiagonal
open ATK.SpectralMeasureLogRate

theorem laplace_le_cut_add_tail (μ : ProbabilityMeasure ℝ)
    (hf : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x)
    (b t : ℝ) (ht : 0 ≤ t) :
    laplace μ t ≤ (μ : Measure ℝ).real (Iic b) +
      Real.exp (-b*t) := by
  let ν := (μ : Measure ℝ)
  have h1 : laplace (ν.restrict (Iic b)) t ≤ ν.real (Iic b) := by
    have hh := spectral_support_upper_bound (ν.restrict (Iic b))
      (ae_restrict_of_ae hf) ht
    simpa [measureReal_restrict_apply_univ] using hh
  have h2 : laplace (ν.restrict (Iic b)ᶜ) t ≤ Real.exp (-b*t) := by
    have hae : ∀ᵐ x ∂ν.restrict (Iic b)ᶜ, b ≤ x := by
      filter_upwards [ae_restrict_mem measurableSet_Iic.compl] with x hx
      exact le_of_lt (lt_of_not_ge hx)
    have hh := spectral_support_upper_bound (ν.restrict (Iic b)ᶜ) hae ht
    rw [measureReal_restrict_apply_univ] at hh
    have hm : ν.real (Iic b)ᶜ ≤ 1 := by
      calc
        _ ≤ ν.real univ := measureReal_mono (subset_univ _)
        _ = 1 := by simp [ν, Measure.real]
    exact hh.trans (by simpa using mul_le_mul_of_nonneg_right hm (Real.exp_pos (-b*t)).le)
  have hs := integral_add_compl (μ := ν) (s := Iic b) measurableSet_Iic
    (laplace_integrable ν hf ht)
  change laplace (ν.restrict (Iic b)) t +
    laplace (ν.restrict (Iic b)ᶜ) t = laplace ν t at hs
  change laplace ν t ≤ _
  rw [← hs]
  exact add_le_add h1 h2

/-- Direct two-time estimate with no limit measure. The finite measured
long-time correlation controls any fixed-time observable correlation. -/
theorem laplace_two_time_bound (μ : ProbabilityMeasure ℝ)
    (hf : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x)
    (b t T : ℝ) (ht : 0 ≤ t) (hT : 0 ≤ T) :
    laplace μ t ≤ Real.exp (b*T)*laplace μ T + Real.exp (-b*t) :=
  (laplace_le_cut_add_tail μ hf b t ht).trans
    (add_le_add_left (ATK.YMMovingTimeLeakage.cut_mass_le_scaled_laplace μ hf hT) _)

#print axioms laplace_two_time_bound

theorem pointwise_gap_of_diagonal
    (μn : ℕ → ProbabilityMeasure ℝ) (T : ℕ → ℝ) (L : ℝ → ℝ)
    (hf : ∀ n, ∀ᵐ x ∂(μn n : Measure ℝ), 0 ≤ x)
    (hT : ∀ n, 0 ≤ T n) (m : ℝ)
    (hdiag : ∀ b < m, Tendsto (fun n => Real.exp (b*T n) *
      laplace (μn n) (T n)) atTop (𝓝 0))
    (hlim : ∀ t ≥ 0, Tendsto (fun n => laplace (μn n) t) atTop (𝓝 (L t)))
    (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ L t ∧ L t ≤ Real.exp (-m*t) := by
  have hnonneg : 0 ≤ L t :=
    ge_of_tendsto (hlim t ht) (Eventually.of_forall fun n =>
      integral_nonneg (fun _ => (Real.exp_pos _).le))
  have hbnd (b : ℝ) (hb : b < m) : L t ≤ Real.exp (-b*t) := by
    have hcut : Tendsto (fun n => (μn n : Measure ℝ).real (Iic b)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hdiag b hb)
        (fun n => ENNReal.toReal_nonneg)
        (fun n => ATK.YMMovingTimeLeakage.cut_mass_le_scaled_laplace _ (hf n) (hT n))
    have hright : Tendsto (fun n => (μn n : Measure ℝ).real (Iic b) +
      Real.exp (-b*t)) atTop (𝓝 (Real.exp (-b*t))) := by
      simpa using hcut.add (tendsto_const_nhds (x := Real.exp (-b*t)))
    exact le_of_tendsto_of_tendsto (hlim t ht) hright
      (Eventually.of_forall fun n => laplace_le_cut_add_tail (μn n) (hf n) b t ht)
  let b : ℕ → ℝ := fun n => m - ((n : ℝ)+1)⁻¹
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hb : Tendsto b atTop (𝓝 m) := by
    simpa [b] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hnat)
  have hbe : Tendsto (fun n => Real.exp (-b n*t)) atTop (𝓝 (Real.exp (-m*t))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp ((hb.neg).mul tendsto_const_nhds))
  exact ⟨hnonneg, ge_of_tendsto hbe (Eventually.of_forall fun n =>
    hbnd (b n) (by dsimp [b]; apply sub_lt_self; positivity))⟩

theorem os_gap_of_pointwise_diagonal
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ATK.OSTransferencia.DadosOS V) (m : ℝ)
    (hfamily : ∀ f : V, ∃ A : ℝ, 0 ≤ A ∧
      ∃ μn : ℕ → ProbabilityMeasure ℝ, ∃ T : ℕ → ℝ, ∃ L : ℝ → ℝ,
        (∀ n, ∀ᵐ x ∂(μn n : Measure ℝ), 0 ≤ x) ∧
        (∀ n, 0 ≤ T n) ∧
        (∀ b < m, Tendsto (fun n => Real.exp (b*T n) * laplace (μn n) (T n))
          atTop (𝓝 0)) ∧
        (∀ t ≥ 0, Tendsto (fun n => laplace (μn n) t) atTop (𝓝 (L t))) ∧
        (∀ t : ℝ, 0 ≤ t →
          D.B f (D.S t f) - D.B f D.Ω * D.B D.Ω f = ((A * L t : ℝ) : ℂ)))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ = 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply D.lacuna_OS _ w hw t ht
  intro f
  obtain ⟨A,hA,μn,T,L,hf,hT,hdiag,hlim,hrep⟩ := hfamily f
  refine ⟨A,?_⟩
  intro s hs
  have h := pointwise_gap_of_diagonal μn T L hf hT m hdiag hlim s hs
  rw [hrep s hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA h.1)]
  simpa only [neg_mul] using mul_le_mul_of_nonneg_left h.2 hA

/-- Pointwise limits of connected correlations and a single bounded
normalized correlation per finite volume suffice for the original OS
consumer; no continuum spectral probability representation is assumed. -/
theorem os_gap_of_pointwise_normalized
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ATK.OSTransferencia.DadosOS V) (m : ℝ)
    (hfamily : ∀ f : V, ∃ A : ℝ, 0 ≤ A ∧
      ∃ μn : ℕ → ProbabilityMeasure ℝ, ∃ T : ℕ → ℝ, ∃ L : ℝ → ℝ, ∃ C : ℝ,
        (∀ n, ∀ᵐ x ∂(μn n : Measure ℝ), 0 ≤ x) ∧
        (∀ n, 0 ≤ T n) ∧ Tendsto T atTop atTop ∧
        (∀ n, Real.exp (m*T n)*laplace (μn n) (T n) ≤ C) ∧
        (∀ t ≥ 0, Tendsto (fun n => laplace (μn n) t) atTop (𝓝 (L t))) ∧
        (∀ t : ℝ, 0 ≤ t →
          D.B f (D.S t f) - D.B f D.Ω * D.B D.Ω f = ((A * L t : ℝ) : ℂ)))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ = 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply os_gap_of_pointwise_diagonal D m _ w hw t ht
  intro f
  obtain ⟨A,hA,μn,T,L,C,hf,hT,hTlim,hnorm,hlim,hrep⟩ := hfamily f
  exact ⟨A,hA,μn,T,L,hf,hT,
    ATK.YMMovingTimeLeakage.diagonal_test_of_normalized_bound μn T C m hTlim hnorm,
    hlim,hrep⟩

#print axioms os_gap_of_pointwise_normalized
#print axioms laplace_le_cut_add_tail
#print axioms pointwise_gap_of_diagonal
#print axioms os_gap_of_pointwise_diagonal
end ATK.YMPointwiseDiagonal
