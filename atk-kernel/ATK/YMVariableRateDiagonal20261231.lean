import ATK.YMPointwiseDiagonal20261231

/-! The terminal rate may be approached by finite-volume rates that are
strictly below it, without a bounded prefactor at the terminal rate. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
namespace ATK.YMVariableRateDiagonal
open ATK.SpectralMeasureLogRate

theorem diagonal_test_of_variable_rate
    (μn : ℕ → ProbabilityMeasure ℝ) (T rates : ℕ → ℝ) (C m : ℝ)
    (hT : Tendsto T atTop atTop) (hT0 : ∀ n, 0 ≤ T n)
    (hrates : Tendsto rates atTop (𝓝 m))
    (hnorm : ∀ n, Real.exp (rates n*T n)*laplace (μn n) (T n) ≤ C) :
    ∀ b < m, Tendsto (fun n => Real.exp (b*T n) *
      laplace (μn n) (T n)) atTop (𝓝 0) := by
  intro b hb
  let r := (b+m)/2
  have hbr : b < r := by dsimp [r]; linarith
  have hrm : r < m := by dsimp [r]; linarith
  have hev : ∀ᶠ n in atTop, r < rates n :=
    hrates.eventually (lt_mem_nhds hrm)
  have hrate : Tendsto (fun n => (b-r)*T n) atTop atBot :=
    hT.const_mul_atTop_of_neg (sub_neg.mpr hbr)
  have hlim : Tendsto (fun n => C*Real.exp ((b-r)*T n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hrate).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n =>
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  · filter_upwards [hev] with n hn
    have hL : 0 ≤ laplace (μn n) (T n) :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have hr : Real.exp (r*T n)*laplace (μn n) (T n) ≤ C :=
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hn.le (hT0 n))) hL).trans (hnorm n)
    calc
      _ = Real.exp ((b-r)*T n) *
        (Real.exp (r*T n)*laplace (μn n) (T n)) := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2 <;> ring
      _ ≤ Real.exp ((b-r)*T n)*C :=
        mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
      _ = _ := mul_comm _ _

theorem os_gap_of_pointwise_variable_rate
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ATK.OSTransferencia.DadosOS V) (m : ℝ)
    (hfamily : ∀ f : V, ∃ A : ℝ, 0 ≤ A ∧
      ∃ μn : ℕ → ProbabilityMeasure ℝ, ∃ T rates : ℕ → ℝ,
      ∃ L : ℝ → ℝ, ∃ C : ℝ,
        (∀ n, ∀ᵐ x ∂(μn n : Measure ℝ), 0 ≤ x) ∧
        (∀ n, 0 ≤ T n) ∧ Tendsto T atTop atTop ∧
        Tendsto rates atTop (𝓝 m) ∧
        (∀ n, Real.exp (rates n*T n)*laplace (μn n) (T n) ≤ C) ∧
        (∀ t ≥ 0, Tendsto (fun n => laplace (μn n) t) atTop (𝓝 (L t))) ∧
        (∀ t : ℝ, 0 ≤ t →
          D.B f (D.S t f) - D.B f D.Ω * D.B D.Ω f = ((A * L t : ℝ) : ℂ)))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ = 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply ATK.YMPointwiseDiagonal.os_gap_of_pointwise_diagonal D m _ w hw t ht
  intro f
  obtain ⟨A,hA,μn,T,rates,L,C,hf,hT,hTlim,hrates,hnorm,hlim,hrep⟩ := hfamily f
  exact ⟨A,hA,μn,T,L,hf,hT,
    diagonal_test_of_variable_rate μn T rates C m hTlim hT hrates hnorm,hlim,hrep⟩

#print axioms diagonal_test_of_variable_rate
#print axioms os_gap_of_pointwise_variable_rate

/-- This family has finite-volume rates strictly below 1, but the
   normalized terminal-rate correlation is exponentially unbounded. -/
noncomputable def exampleRate (n : ℕ) : ℝ := 1 - ((n : ℝ)+1)⁻¹
noncomputable def exampleTime (n : ℕ) : ℝ := ((n : ℝ)+1)^2
noncomputable def exampleMeasure (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac (exampleRate n), inferInstance⟩

theorem example_variable_normalization (n : ℕ) :
    Real.exp (exampleRate n * exampleTime n) *
      laplace (exampleMeasure n) (exampleTime n) = 1 := by
  change Real.exp (exampleRate n * exampleTime n) *
    laplace (Measure.dirac (exampleRate n)) (exampleTime n) = 1
  rw [laplace, integral_dirac, ← Real.exp_add]
  convert Real.exp_zero using 1
  ring

theorem example_terminal_normalization (n : ℕ) :
    Real.exp (1 * exampleTime n) * laplace (exampleMeasure n) (exampleTime n) =
      Real.exp ((n : ℝ)+1) := by
  change Real.exp (1 * exampleTime n) *
    laplace (Measure.dirac (exampleRate n)) (exampleTime n) = _
  rw [laplace, integral_dirac, ← Real.exp_add]
  congr 1
  have h : ((n : ℝ)+1) ≠ 0 := by positivity
  unfold exampleRate exampleTime
  field_simp <;> ring

theorem example_terminal_unbounded :
    Tendsto (fun n => Real.exp (1 * exampleTime n) *
      laplace (exampleMeasure n) (exampleTime n)) atTop atTop := by
  simp_rw [example_terminal_normalization]
  exact Real.tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

theorem example_rates_tendsto : Tendsto exampleRate atTop (𝓝 1) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  unfold exampleRate; simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hnat)

theorem example_time_tendsto : Tendsto exampleTime atTop atTop := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  unfold exampleTime; simpa [pow_two] using hnat.atTop_mul_atTop₀ hnat

theorem example_nonnegative_support (n : ℕ) :
    ∀ᵐ x ∂(exampleMeasure n : Measure ℝ), 0 ≤ x := by
  change ∀ᵐ x ∂Measure.dirac (exampleRate n), 0 ≤ x
  rw [ae_dirac_eq]
  change 0 ≤ exampleRate n
  unfold exampleRate
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem example_pointwise_limit (t : ℝ) :
    Tendsto (fun n => laplace (exampleMeasure n) t) atTop (𝓝 (Real.exp (-t))) := by
  have heq (n : ℕ) : laplace (exampleMeasure n) t = Real.exp (-exampleRate n*t) := by
    change laplace (Measure.dirac (exampleRate n)) t = _
    rw [laplace,integral_dirac]
  simp_rw [heq]
  simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp
    (example_rates_tendsto.neg.mul (tendsto_const_nhds (x := t))))

#print axioms example_nonnegative_support
#print axioms example_pointwise_limit
#print axioms example_rates_tendsto
#print axioms example_time_tendsto
#print axioms example_variable_normalization
#print axioms example_terminal_normalization
#print axioms example_terminal_unbounded
end ATK.YMVariableRateDiagonal
