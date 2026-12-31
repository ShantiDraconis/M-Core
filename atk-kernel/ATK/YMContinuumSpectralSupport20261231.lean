import ATK.SpectralMeasureLogRate20261230
import ATK.OSTransferencia
import Mathlib.MeasureTheory.Measure.Portmanteau

open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace
namespace ATK.YMContinuumSpectralSupport

theorem support_ge_of_weak_limit
    (μn : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hweak : Tendsto μn atTop (𝓝 μ))
    (en : ℕ → ℝ) (m : ℝ) (hm : Tendsto en atTop (𝓝 m))
    (hfloor : ∀ n, ∀ᵐ x ∂(μn n : Measure ℝ), en n ≤ x) :
    (μ : Measure ℝ).support ⊆ Ici m := by
  intro x hx
  by_contra hn
  have hxm : x < m := lt_of_not_ge hn
  let b := (x+m)/2
  have hb : b < m := by dsimp [b]; linarith
  have hxb : x < b := by dsimp [b]; linarith
  have hev : ∀ᶠ n in atTop, (μn n : Measure ℝ) (Iio b) = 0 := by
    filter_upwards [(tendsto_order.1 hm).1 b hb] with n hbn
    apply le_antisymm ?_ bot_le
    calc
      _ ≤ (μn n : Measure ℝ) ∅ := by
        apply measure_mono_ae
        filter_upwards [hfloor n] with y hy hy'
        exact False.elim ((not_lt_of_ge (hbn.le.trans hy)) hy')
      _ = 0 := measure_empty
  have hpm := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak
    (G := Iio b) isOpen_Iio
  have hz : (atTop : Filter ℕ).liminf (fun n => (μn n : Measure ℝ) (Iio b)) = 0 := by
    rw [liminf_congr hev]
    simp
  rw [hz] at hpm
  exact (not_lt_of_ge hpm) ((Measure.mem_support_iff_forall x).1 hx _ (Iio_mem_nhds hxb))

theorem edge_mass_retained
    (μn : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hweak : Tendsto μn atTop (𝓝 μ)) (b : ℝ) (c : ℝ≥0∞)
    (hmass : ∃ᶠ n in atTop, c ≤ (μn n : Measure ℝ) (Iic b)) :
    c ≤ (μ : Measure ℝ) (Iic b) :=
  (le_limsup_of_frequently_le hmass).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak isClosed_Iic)

theorem exact_edge_of_weak_limit
    (μn : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hweak : Tendsto μn atTop (𝓝 μ))
    (en : ℕ → ℝ) (m : ℝ) (hm : Tendsto en atTop (𝓝 m))
    (hfloor : ∀ n, ∀ᵐ x ∂(μn n : Measure ℝ), en n ≤ x)
    (hmass : ∀ ε > 0, ∃ c : ℝ≥0∞, 0 < c ∧
      ∃ᶠ n in atTop, c ≤ (μn n : Measure ℝ) (Iic (m+ε))) :
    sInf (μ : Measure ℝ).support = m := by
  have hsub := support_ge_of_weak_limit μn μ hweak en m hm hfloor
  have hne : (μ : Measure ℝ).support.Nonempty := by
    by_contra h
    have hempty : (μ : Measure ℝ).support = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hμ := Measure.support_eq_empty_iff.mp hempty
    have := congrArg (fun q : Measure ℝ => q univ) hμ
    simp at this
  have hbd : BddBelow (μ : Measure ℝ).support := ⟨m,hsub⟩
  apply le_antisymm ?_ (le_csInf hne hsub)
  by_contra! hlt
  let ε := (sInf (μ : Measure ℝ).support-m)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨c,hc,hfreq⟩ := hmass ε he
  have hp := hc.trans_le (edge_mass_retained μn μ hweak (m+ε) c hfreq)
  have hle : (μ : Measure ℝ) (Iic (m+ε)) ≤
      (μ : Measure ℝ) (Iic (m+ε) ∩ (μ : Measure ℝ).support) := by
    apply measure_mono_ae
    filter_upwards [(μ : Measure ℝ).support_mem_ae] with y hy hs
    exact ⟨hs,hy⟩
  obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (hp.trans_le hle).ne'
  have hsy := csInf_le hbd hy.2
  have hy' : y ≤ m+ε := hy.1
  dsimp [ε] at hy'
  linarith

theorem exact_rate_of_weak_limit
    (μn : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hweak : Tendsto μn atTop (𝓝 μ))
    (en : ℕ → ℝ) (m : ℝ) (hm : Tendsto en atTop (𝓝 m))
    (hfloor : ∀ n, ∀ᵐ x ∂(μn n : Measure ℝ), en n ≤ x)
    (hmass : ∀ ε > 0, ∃ c : ℝ≥0∞, 0 < c ∧
      ∃ᶠ n in atTop, c ≤ (μn n : Measure ℝ) (Iic (m+ε))) :
    Tendsto (fun t : ℝ => -(Real.log (ATK.SpectralMeasureLogRate.laplace μ t))/t)
      atTop (𝓝 m) := by
  have hsub := support_ge_of_weak_limit μn μ hweak en m hm hfloor
  have hne : (μ : Measure ℝ).support.Nonempty := by
    by_contra h
    have hempty : (μ : Measure ℝ).support = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hμ := Measure.support_eq_empty_iff.mp hempty
    have := congrArg (fun q : Measure ℝ => q univ) hμ
    simp at this
  rw [← exact_edge_of_weak_limit μn μ hweak en m hm hfloor hmass]
  exact ATK.SpectralMeasureLogRate.spectral_log_rate_eq_support_inf μ hne ⟨m,hsub⟩


/-- The native OS transfer is obtained from finite spectral lower bounds and a
    faithful weak limit of normalized spectral measures. No continuum gap is
    a premise. No near-edge mass hypothesis is needed for this lower bound. -/
theorem os_gap_of_weak_spectral_limits
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ATK.OSTransferencia.DadosOS V) (m : ℝ)
    (hfamily : ∀ f : V, ∃ A : ℝ, 0 ≤ A ∧
      ∃ μn : ℕ → ProbabilityMeasure ℝ, ∃ μ : ProbabilityMeasure ℝ,
      ∃ en : ℕ → ℝ,
        Tendsto μn atTop (𝓝 μ) ∧ Tendsto en atTop (𝓝 m) ∧
        (∀ n, ∀ᵐ x ∂(μn n : Measure ℝ), en n ≤ x) ∧
        (∀ t : ℝ, 0 ≤ t →
          D.B f (D.S t f) - D.B f D.Ω * D.B D.Ω f =
            ((A * ATK.SpectralMeasureLogRate.laplace μ t : ℝ) : ℂ)))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ = 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply D.lacuna_OS _ w hw t ht
  intro f
  obtain ⟨A,hA,μn,μ,en,hweak,hm,hfloor,hrep⟩ := hfamily f
  have hsub := support_ge_of_weak_limit μn μ hweak en m hm hfloor
  have hsupp : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ (μ : Measure ℝ).support := (μ : Measure ℝ).support_mem_ae
  have hae : ∀ᵐ x ∂(μ : Measure ℝ), m ≤ x := hsupp.mono (fun x hx => hsub hx)
  refine ⟨A,?_⟩
  intro s hs
  rw [hrep s hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  · have hu := ATK.SpectralMeasureLogRate.spectral_support_upper_bound μ hae hs
    have hmass : (μ : Measure ℝ).real univ = 1 := by
      simp [Measure.real]
    rw [hmass,one_mul] at hu
    simpa only [neg_mul] using mul_le_mul_of_nonneg_left hu hA
  · apply mul_nonneg hA
    unfold ATK.SpectralMeasureLogRate.laplace
    exact integral_nonneg (fun x => (Real.exp_pos _).le)

/-- Physical time sampler with a quantified mesh residual: no rounding of
    t/a is treated as an equality. -/
noncomputable def timeSample (a t : ℝ) : ℕ := ⌊t/a⌋₊

theorem timeSample_bounds {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t-a ≤ a*(timeSample a t : ℝ) ∧ a*(timeSample a t : ℝ) ≤ t := by
  unfold timeSample
  have h₁ := Nat.floor_le (div_nonneg ht ha.le)
  have h₂ := Nat.lt_floor_add_one (t/a)
  have h₃ := (le_div_iff₀ ha).1 h₁
  have h₄ := (div_lt_iff₀ ha).1 h₂
  constructor <;> nlinarith

theorem timeSample_tendsto (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (ha0 : Tendsto a atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => a n*(timeSample (a n) t : ℝ)) atTop (𝓝 t) := by
  have hlow : Tendsto (fun n => t-a n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x:=t)).sub ha0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => (timeSample_bounds (ha n) ht).1)
    (fun n => (timeSample_bounds (ha n) ht).2)

/-- Pass genuine finite transfer inequalities directly to an identified OS
    connected correlation. In contrast to a spectral-measure route, no
    continuum spectral representation or near-edge mass premise is required. -/
theorem os_gap_of_sampled_transfer_limits
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ATK.OSTransferencia.DadosOS V) (m : ℝ)
    (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    (S : ∀ n, H n →L[ℂ] H n) (v : ∀ _f : V, ∀ n, H n)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hpow : ∀ n k : ℕ, ‖(S n)^k‖ ≤ Real.exp (-(a n*m*k)))
    (hsize : ∀ f : V, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖v f n‖^2 ≤ C)
    (hfaithful : ∀ f : V, ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n => ⟪v f n, ((S n)^(timeSample (a n) t)) (v f n)⟫_ℂ)
        atTop (𝓝 (D.B f (D.S t f) - D.B f D.Ω * D.B D.Ω f)))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ = 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply D.lacuna_OS _ w hw t ht
  intro f
  obtain ⟨C,hC,hv⟩ := hsize f
  refine ⟨C, fun s hs => ?_⟩
  have hleft := (hfaithful f s hs).norm
  have hsample := timeSample_tendsto a ha ha0 hs
  have hright : Tendsto (fun n => C * Real.exp (-(m*(a n*(timeSample (a n) s : ℝ)))))
      atTop (𝓝 (C*Real.exp (-(m*s)))) :=
    ((Real.continuous_exp.tendsto _).comp
      (((tendsto_const_nhds (x:=m)).mul hsample).neg)).const_mul C
  apply le_of_tendsto_of_tendsto' hleft hright
  intro n
  let k := timeSample (a n) s
  calc
    ‖⟪v f n, ((S n)^k) (v f n)⟫_ℂ‖ ≤ ‖v f n‖ * ‖((S n)^k) (v f n)‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖v f n‖ * (‖(S n)^k‖ * ‖v f n‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖v f n‖^2 * ‖(S n)^k‖ := by ring
    _ ≤ C * Real.exp (-(a n*m*k)) :=
      mul_le_mul (hv n) (hpow n k) (norm_nonneg _) hC
    _ = C * Real.exp (-(m*(a n*(timeSample (a n) s : ℝ)))) := by
      dsimp [k]
      congr 2
      ring

end ATK.YMContinuumSpectralSupport
#print axioms ATK.YMContinuumSpectralSupport.timeSample_bounds
#print axioms ATK.YMContinuumSpectralSupport.timeSample_tendsto
#print axioms ATK.YMContinuumSpectralSupport.os_gap_of_sampled_transfer_limits
#print axioms ATK.YMContinuumSpectralSupport.os_gap_of_weak_spectral_limits
#print axioms ATK.YMContinuumSpectralSupport.support_ge_of_weak_limit
#print axioms ATK.YMContinuumSpectralSupport.edge_mass_retained
#print axioms ATK.YMContinuumSpectralSupport.exact_edge_of_weak_limit
#print axioms ATK.YMContinuumSpectralSupport.exact_rate_of_weak_limit

