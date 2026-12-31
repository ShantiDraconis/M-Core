import ATK.YMWeakSpectralLeakage20261231

/-! A diagonal finite-volume spectral test: only one physical time per
approximation is required, and the finite-volume spectral measures may have
subthreshold pollution. All spectral weights are retained. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
namespace ATK.YMMovingTimeLeakage

theorem cut_mass_le_scaled_laplace (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ell b t : ℝ} (hf : ∀ᵐ x ∂μ, ell ≤ x) (ht : 0 ≤ t) :
    μ.real (Iic b) ≤ Real.exp (b*t) * ATK.SpectralMeasureLogRate.laplace μ t := by
  have hle : μ (Iic b) ≤ μ (Icc ell b) :=
    measure_mono_ae (hf.mono (fun x hx hxb => ⟨hx,hxb⟩))
  have hr : μ.real (Iic b) ≤ μ.real (Icc ell b) :=
    ENNReal.toReal_mono (measure_ne_top μ _) hle
  have hh := ATK.SpectralMeasureLogRate.spectral_support_lower_bound μ hf ht (b:=b)
  calc
    μ.real (Iic b) ≤ μ.real (Icc ell b) := hr
    _ = Real.exp (b*t) * (μ.real (Icc ell b) * Real.exp (-b*t)) := by
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le

theorem leakage_of_diagonal_test
    (μn : ℕ → ProbabilityMeasure ℝ) (T : ℕ → ℝ)
    (hf : ∀ n, ∀ᵐ x ∂(μn n : Measure ℝ), 0 ≤ x)
    (hT : ∀ n, 0 ≤ T n) (m : ℝ)
    (hdiag : ∀ b < m, Tendsto (fun n => Real.exp (b*T n) *
      ATK.SpectralMeasureLogRate.laplace (μn n) (T n)) atTop (𝓝 0)) :
    ∀ b < m, (atTop : Filter ℕ).limsup (fun n => (μn n : Measure ℝ) (Iic b)) = 0 := by
  intro b hb
  have hlim : Tendsto (fun n => (μn n : Measure ℝ) (Iic b)) atTop (𝓝 (0 : ℝ≥0∞)) := by
    have aux : Tendsto (fun n => (μn n : Measure ℝ).real (Iic b)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hdiag b hb)
        (fun n => ENNReal.toReal_nonneg) (fun n => cut_mass_le_scaled_laplace _ (hf n) (hT n))
    have hv := ENNReal.tendsto_ofReal aux
    simpa using hv
  exact hlim.limsup_eq

/-- A single finite-scale exponential estimate at a growing time, with
an error budget that is small after scaling by each strict subgap rate,
suffices. No exact lower spectral support at a finite stage is assumed. -/
theorem diagonal_test_of_error_envelope
    (μn : ℕ → ProbabilityMeasure ℝ) (T E : ℕ → ℝ)
    (C m : ℝ) (hT : Tendsto T atTop atTop)
    (hbound : ∀ n, ATK.SpectralMeasureLogRate.laplace (μn n) (T n) ≤
      C * Real.exp (-m*T n) + E n)
    (herror : ∀ b < m, Tendsto (fun n => Real.exp (b*T n) * E n) atTop (𝓝 0)) :
    ∀ b < m, Tendsto (fun n => Real.exp (b*T n) *
      ATK.SpectralMeasureLogRate.laplace (μn n) (T n)) atTop (𝓝 0) := by
  intro b hb
  have hexp : Tendsto (fun n => Real.exp ((b-m)*T n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hT.const_mul_atTop_of_neg (sub_neg.mpr hb))
  have hsum : Tendsto (fun n => C*Real.exp ((b-m)*T n) +
      Real.exp (b*T n)*E n) atTop (𝓝 0) := by
    simpa using (hexp.const_mul C).add (herror b hb)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
  · intro n
    exact mul_nonneg (Real.exp_pos _).le (integral_nonneg (fun x => (Real.exp_pos _).le))
  · intro n
    calc
      _ ≤ Real.exp (b*T n) * (C*Real.exp (-m*T n)+E n) :=
        mul_le_mul_of_nonneg_left (hbound n) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_add, mul_left_comm (Real.exp (b*T n)) C, ← Real.exp_add]
        congr 2 <;> ring

/-- Measure a single normalized correlation at each approximation.
A bounded normalized correlation, even without exact finite-volume support,
implies the full diagonal test. -/
theorem diagonal_test_of_normalized_bound
    (μn : ℕ → ProbabilityMeasure ℝ) (T : ℕ → ℝ)
    (C m : ℝ) (hT : Tendsto T atTop atTop)
    (hnorm : ∀ n, Real.exp (m*T n) *
      ATK.SpectralMeasureLogRate.laplace (μn n) (T n) ≤ C) :
    ∀ b < m, Tendsto (fun n => Real.exp (b*T n) *
      ATK.SpectralMeasureLogRate.laplace (μn n) (T n)) atTop (𝓝 0) := by
  apply diagonal_test_of_error_envelope μn T (fun _ => 0) C m hT
  · intro n
    have hb := mul_le_mul_of_nonneg_left (hnorm n) (Real.exp_pos (-m*T n)).le
    rw [← mul_assoc, ← Real.exp_add] at hb
    have he : -m*T n + m*T n = 0 := by ring
    rw [he, Real.exp_zero, one_mul] at hb
    simpa [mul_comm] using hb
  · intro b hb
    simp

theorem os_gap_of_diagonal_test
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ATK.OSTransferencia.DadosOS V) (m : ℝ)
    (hfamily : ∀ f : V, ∃ A : ℝ, 0 ≤ A ∧
      ∃ μn : ℕ → ProbabilityMeasure ℝ, ∃ μ : ProbabilityMeasure ℝ,
      ∃ T : ℕ → ℝ,
        Tendsto μn atTop (𝓝 μ) ∧
        (∀ n, ∀ᵐ x ∂(μn n : Measure ℝ), 0 ≤ x) ∧
        (∀ n, 0 ≤ T n) ∧
        (∀ b < m, Tendsto (fun n => Real.exp (b*T n) *
          ATK.SpectralMeasureLogRate.laplace (μn n) (T n)) atTop (𝓝 0)) ∧
        (∀ t : ℝ, 0 ≤ t →
          D.B f (D.S t f) - D.B f D.Ω * D.B D.Ω f =
            ((A * ATK.SpectralMeasureLogRate.laplace μ t : ℝ) : ℂ)))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ = 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply ATK.YMWeakSpectralLeakage.os_gap_of_vanishing_spectral_leakage D m _ w hw t ht
  intro f
  obtain ⟨A,hA,μn,μ,T,hweak,hf,hT,hdiag,hrep⟩ := hfamily f
  exact ⟨A,hA,μn,μ,hweak,leakage_of_diagonal_test μn T hf hT m hdiag,hrep⟩

/-- Exact OS consumer from a bounded normalized correlation at the
diagonal sequence of growing physical times. The faithful identification of
the continuum spectral measures remains an independent premise. -/
theorem os_gap_of_normalized_diagonal
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ATK.OSTransferencia.DadosOS V) (m : ℝ)
    (hfamily : ∀ f : V, ∃ A : ℝ, 0 ≤ A ∧
      ∃ μn : ℕ → ProbabilityMeasure ℝ, ∃ μ : ProbabilityMeasure ℝ,
      ∃ T : ℕ → ℝ, ∃ C : ℝ,
        Tendsto μn atTop (𝓝 μ) ∧
        (∀ n, ∀ᵐ x ∂(μn n : Measure ℝ), 0 ≤ x) ∧
        (∀ n, 0 ≤ T n) ∧ Tendsto T atTop atTop ∧
        (∀ n, Real.exp (m*T n) *
          ATK.SpectralMeasureLogRate.laplace (μn n) (T n) ≤ C) ∧
        (∀ t : ℝ, 0 ≤ t →
          D.B f (D.S t f) - D.B f D.Ω * D.B D.Ω f =
            ((A * ATK.SpectralMeasureLogRate.laplace μ t : ℝ) : ℂ)))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ = 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply os_gap_of_diagonal_test D m _ w hw t ht
  intro f
  obtain ⟨A,hA,μn,μ,T,C,hweak,hf,hT,hTlim,hnorm,hrep⟩ := hfamily f
  exact ⟨A,hA,μn,μ,T,hweak,hf,hT,diagonal_test_of_normalized_bound μn T C m hTlim hnorm,hrep⟩

#print axioms cut_mass_le_scaled_laplace
#print axioms leakage_of_diagonal_test
#print axioms diagonal_test_of_error_envelope
#print axioms diagonal_test_of_normalized_bound
#print axioms os_gap_of_diagonal_test
#print axioms os_gap_of_normalized_diagonal
end ATK.YMMovingTimeLeakage
