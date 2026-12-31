import ATK.YMContinuumSpectralSupport20261231

/-! Native OS criterion tolerating spectral pollution. The exact finite-volume
lower support bound is replaced by asymptotic vanishing of each closed
strictly subthreshold spectral mass. This is necessary as well as sufficient
for the weak limit to have the target spectral floor. No assertion of a
Yang–Mills continuum construction or a physical positive gap is made. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace
namespace ATK.YMWeakSpectralLeakage

theorem support_floor_iff_vanishing_leakage
    (μn : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hweak : Tendsto μn atTop (𝓝 μ)) (m : ℝ) :
    (μ : Measure ℝ).support ⊆ Ici m ↔
      ∀ b < m, (atTop : Filter ℕ).limsup (fun n => (μn n : Measure ℝ) (Iic b)) = 0 := by
  constructor
  · intro hfloor b hb
    have hz : (μ : Measure ℝ) (Iic b) = 0 := by
      apply le_antisymm ?_ bot_le
      calc
        _ ≤ (μ : Measure ℝ) ∅ := by
          apply measure_mono_ae
          filter_upwards [(μ : Measure ℝ).support_mem_ae] with x hx hxb
          exact False.elim ((not_le_of_gt hb)
            ((hfloor hx).trans hxb))
        _ = 0 := measure_empty
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak
      (F := Iic b) isClosed_Iic
    rw [hz] at hport
    exact le_antisymm hport bot_le
  · intro hleak x hx
    by_contra hn
    have hxm : x < m := lt_of_not_ge hn
    let b := (x+m)/2
    have hb : b < m := by dsimp [b]; linarith
    have hxb : x < b := by dsimp [b]; linarith
    have hpos : 0 < (μ : Measure ℝ) (Iio b) :=
      (Measure.mem_support_iff_forall x).1 hx _ (Iio_mem_nhds hxb)
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak
      (G := Iio b) isOpen_Iio
    have hss : (atTop : Filter ℕ).limsup (fun n => (μn n : Measure ℝ) (Iio b)) ≤
        (atTop : Filter ℕ).limsup (fun n => (μn n : Measure ℝ) (Iic b)) := by
      exact limsup_le_limsup (Eventually.of_forall (fun n => measure_mono Iio_subset_Iic_self))
    have hls : (atTop : Filter ℕ).liminf (fun n => (μn n : Measure ℝ) (Iio b)) ≤
        (atTop : Filter ℕ).limsup (fun n => (μn n : Measure ℝ) (Iio b)) :=
      liminf_le_limsup
    have hzero := hport.trans (hls.trans hss)
    rw [hleak b hb] at hzero
    exact (not_lt_of_ge hzero) hpos

/-- A moving exact finite-volume floor implies the weaker leakage condition.
The latter also permits nonzero sub-gap weight at every finite volume. -/
theorem vanishing_leakage_of_moving_floor
    (μn : ℕ → ProbabilityMeasure ℝ) (en : ℕ → ℝ) (m : ℝ)
    (hm : Tendsto en atTop (𝓝 m))
    (hfloor : ∀ n, ∀ᵐ x ∂(μn n : Measure ℝ), en n ≤ x) :
    ∀ b < m, (atTop : Filter ℕ).limsup (fun n => (μn n : Measure ℝ) (Iic b)) = 0 := by
  intro b hb
  have hev : ∀ᶠ n in atTop, (μn n : Measure ℝ) (Iic b) = 0 := by
    filter_upwards [(tendsto_order.1 hm).1 b hb] with n hbn
    apply le_antisymm ?_ bot_le
    calc
      _ ≤ (μn n : Measure ℝ) ∅ := by
        apply measure_mono_ae
        filter_upwards [hfloor n] with y hy hy'
        exact False.elim ((not_le_of_gt hbn) (hy.trans hy'))
      _ = 0 := measure_empty
  rw [limsup_congr hev]
  simp

/-- Replay the actual OS contraction consumer with asymptotic subthreshold
mass control instead of an exact gap at each finite stage. -/
theorem os_gap_of_vanishing_spectral_leakage
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ATK.OSTransferencia.DadosOS V) (m : ℝ)
    (hfamily : ∀ f : V, ∃ A : ℝ, 0 ≤ A ∧
      ∃ μn : ℕ → ProbabilityMeasure ℝ, ∃ μ : ProbabilityMeasure ℝ,
        Tendsto μn atTop (𝓝 μ) ∧
        (∀ b < m, (atTop : Filter ℕ).limsup
          (fun n => (μn n : Measure ℝ) (Iic b)) = 0) ∧
        (∀ t : ℝ, 0 ≤ t →
          D.B f (D.S t f) - D.B f D.Ω * D.B D.Ω f =
            ((A * ATK.SpectralMeasureLogRate.laplace μ t : ℝ) : ℂ)))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ = 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply D.lacuna_OS _ w hw t ht
  intro f
  obtain ⟨A,hA,μn,μ,hweak,hleak,hrep⟩ := hfamily f
  have hsub := (support_floor_iff_vanishing_leakage μn μ hweak m).2 hleak
  have hsupp : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ (μ : Measure ℝ).support :=
    (μ : Measure ℝ).support_mem_ae
  have hae : ∀ᵐ x ∂(μ : Measure ℝ), m ≤ x := hsupp.mono (fun x hx => hsub hx)
  refine ⟨A,?_⟩
  intro s hs
  rw [hrep s hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  · have hu := ATK.SpectralMeasureLogRate.spectral_support_upper_bound μ hae hs
    have hmass : (μ : Measure ℝ).real univ = 1 := by simp [Measure.real]
    rw [hmass,one_mul] at hu
    simpa only [neg_mul] using mul_le_mul_of_nonneg_left hu hA
  · apply mul_nonneg hA
    unfold ATK.SpectralMeasureLogRate.laplace
    exact integral_nonneg (fun x => (Real.exp_pos _).le)

#print axioms support_floor_iff_vanishing_leakage
#print axioms vanishing_leakage_of_moving_floor
#print axioms os_gap_of_vanishing_spectral_leakage
end ATK.YMWeakSpectralLeakage
