import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import ATK.RHIntegralBose20270102

-- Serve a: rh (cota de Gabcke, tijolo 3b). Círculo de Hankel = salto no corte.

/-! # Contorno de Hankel: o círculo em volta da origem

Para `f(z) = 1/(eᶻ − 1)`, `0 < δ < 2π` e `Re s > 1`, a integral no círculo `|z| = δ` de
`z^s f(z)` (com o ramo levantado `exp(s(log δ + iφ))`, `φ ∈ [0, 2π]`) vale
`(e^{2πis} − 1)·∫₀^δ x^{s−1} f(x) dx`. É o passo de Cauchy da integral de contorno de Riemann,
provado aqui sem teorema de Cauchy: derivada em `δ` + teorema fundamental em `φ`.
-/

namespace ATK.RHHankel
open Complex Set Filter Topology MeasureTheory intervalIntegral

/-- `f(z) = 1/(eᶻ − 1)`. -/
noncomputable def f (z : ℂ) : ℂ := (cexp z - 1)⁻¹

/-- Ponto do círculo. -/
noncomputable def pt (δ φ : ℝ) : ℂ := (δ : ℂ) * cexp (φ * I)

/-- Ramo levantado de `z^s` no círculo. -/
noncomputable def lift (s : ℂ) (δ φ : ℝ) : ℂ := cexp (s * ((Real.log δ : ℂ) + φ * I))

noncomputable def u (s : ℂ) (δ φ : ℝ) : ℂ := lift s δ φ * f (pt δ φ)

theorem norm_pt (δ φ : ℝ) (hδ : 0 ≤ δ) : ‖pt δ φ‖ = δ := by
  rw [pt, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ]

theorem exp_pt_ne_one {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) (φ : ℝ) :
    cexp (pt δ φ) - 1 ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  have hn' := congrArg (‖·‖) hn
  simp only [norm_pt δ φ h0.le, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hn'
  rcases eq_or_ne n 0 with rfl | hne
  · simp at hn'; linarith
  · have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    nlinarith [Real.pi_pos]

/-- Derivada de `f`. -/
noncomputable def f' (z : ℂ) : ℂ := -(cexp z) / (cexp z - 1) ^ 2

theorem hasDerivAt_f {z : ℂ} (hz : cexp z - 1 ≠ 0) : HasDerivAt f (f' z) z := by
  have h1 : HasDerivAt (fun x => cexp x - 1) (cexp z) z := (Complex.hasDerivAt_exp z).sub_const 1
  have h2 := (hasDerivAt_inv hz).comp z h1
  refine h2.congr_deriv ?_
  simp only [f']; ring

/-- Derivada em `δ`. -/
noncomputable def dδ (s : ℂ) (δ φ : ℝ) : ℂ :=
  lift s δ φ * (s / δ) * f (pt δ φ) + lift s δ φ * (f' (pt δ φ) * cexp (φ * I))

/-- Derivada em `φ`. -/
noncomputable def dφ (s : ℂ) (δ φ : ℝ) : ℂ :=
  lift s δ φ * (s * I) * f (pt δ φ) + lift s δ φ * (f' (pt δ φ) * (δ * cexp (φ * I) * I))

theorem hasDerivAt_u_δ (s : ℂ) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) (φ : ℝ) :
    HasDerivAt (fun d => u s d φ) (dδ s δ φ) δ := by
  have hlog : HasDerivAt (fun d : ℝ => ((Real.log d : ℝ) : ℂ)) ((δ⁻¹ : ℝ) : ℂ) δ :=
    (Real.hasDerivAt_log h0.ne').ofReal_comp
  have hin : HasDerivAt (fun d : ℝ => s * ((Real.log d : ℂ) + φ * I)) (s * ((δ⁻¹ : ℝ) : ℂ)) δ := by
    simpa using (hlog.add_const ((φ : ℂ) * I)).const_mul s
  have hl : HasDerivAt (fun d => lift s d φ) (lift s δ φ * (s * ((δ⁻¹ : ℝ) : ℂ))) δ := by
    simpa [lift] using hin.cexp
  have hp : HasDerivAt (fun d : ℝ => pt d φ) (cexp (φ * I)) δ := by
    simpa [pt] using (hasDerivAt_id δ).ofReal_comp.mul_const (cexp (φ * I))
  have hfc : HasDerivAt (fun d : ℝ => f (pt d φ)) (f' (pt δ φ) * cexp (φ * I)) δ :=
    HasDerivAt.comp (h := fun d : ℝ => pt d φ) δ (hasDerivAt_f (exp_pt_ne_one h0 h2 φ)) hp
  have := hl.mul hfc
  exact this.congr_deriv (by unfold dδ; push_cast; ring)

theorem hasDerivAt_u_φ (s : ℂ) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) (φ : ℝ) :
    HasDerivAt (fun p => u s δ p) (dφ s δ φ) φ := by
  have hin : HasDerivAt (fun p : ℝ => s * ((Real.log δ : ℂ) + p * I)) (s * I) φ := by
    have := ((hasDerivAt_id φ).ofReal_comp.mul_const I).const_add (Real.log δ : ℂ)
    simpa using this.const_mul s
  have hl : HasDerivAt (fun p => lift s δ p) (lift s δ φ * (s * I)) φ := by
    simpa [lift] using hin.cexp
  have he : HasDerivAt (fun p : ℝ => cexp (p * I)) (cexp (φ * I) * I) φ := by
    simpa using ((hasDerivAt_id φ).ofReal_comp.mul_const I).cexp
  have hp : HasDerivAt (fun p : ℝ => pt δ p) (δ * (cexp (φ * I) * I)) φ := by
    simpa [pt] using he.const_mul (δ : ℂ)
  have hfc : HasDerivAt (fun p : ℝ => f (pt δ p)) (f' (pt δ φ) * (δ * (cexp (φ * I) * I))) φ :=
    HasDerivAt.comp (h := fun p : ℝ => pt δ p) φ (hasDerivAt_f (exp_pt_ne_one h0 h2 φ)) hp
  have := hl.mul hfc
  exact this.congr_deriv (by unfold dφ; ring)

/-- Relação de Cauchy–Riemann do levantamento: `∂_φ u = iδ·∂_δ u`. -/
theorem dφ_eq (s : ℂ) {δ : ℝ} (h0 : 0 < δ) (φ : ℝ) : dφ s δ φ = I * δ * dδ s δ φ := by
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  simp only [dφ, dδ]; field_simp


theorem contAt_f_pt {d φ : ℝ} (h0 : 0 < d) (h2 : d < 2 * Real.pi) :
    ContinuousAt (fun p : ℝ × ℝ => f (pt p.1 p.2)) (d, φ) := by
  have hne := exp_pt_ne_one h0 h2 φ
  unfold f pt at *
  fun_prop (disch := exact hne)

theorem contAt_f'_pt {d φ : ℝ} (h0 : 0 < d) (h2 : d < 2 * Real.pi) :
    ContinuousAt (fun p : ℝ × ℝ => f' (pt p.1 p.2)) (d, φ) := by
  have hne := exp_pt_ne_one h0 h2 φ
  have hne2 : (cexp (pt d φ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  unfold f' pt at *
  fun_prop (disch := exact hne2)

theorem contAt_lift (s : ℂ) {d φ : ℝ} (h0 : 0 < d) :
    ContinuousAt (fun p : ℝ × ℝ => lift s p.1 p.2) (d, φ) := by
  have hlog : ContinuousAt (fun p : ℝ × ℝ => Real.log p.1) (d, φ) :=
    ContinuousAt.comp (g := Real.log) (f := Prod.fst) (x := (d, φ)) (Real.continuousAt_log h0.ne') continuousAt_fst
  unfold lift
  have : ContinuousAt (fun p : ℝ × ℝ => ((Real.log p.1 : ℝ) : ℂ)) (d, φ) :=
    Complex.continuous_ofReal.continuousAt.comp hlog
  fun_prop

theorem contAt_dδ (s : ℂ) {d φ : ℝ} (h0 : 0 < d) (h2 : d < 2 * Real.pi) :
    ContinuousAt (fun p : ℝ × ℝ => dδ s p.1 p.2) (d, φ) := by
  have h1 := contAt_lift s (φ := φ) h0
  have h3 := contAt_f_pt (φ := φ) h0 h2
  have h4 := contAt_f'_pt (φ := φ) h0 h2
  have hd : ((d, φ) : ℝ × ℝ).1 ≠ 0 := h0.ne'
  have hdiv : ContinuousAt (fun p : ℝ × ℝ => s / (p.1 : ℂ)) (d, φ) := by
    refine continuousAt_const.div (by fun_prop) ?_
    exact_mod_cast h0.ne'
  unfold dδ
  exact ((h1.mul hdiv).mul h3).add (h1.mul (h4.mul (by fun_prop)))

theorem contAt_dφ (s : ℂ) {d φ : ℝ} (h0 : 0 < d) (h2 : d < 2 * Real.pi) :
    ContinuousAt (fun p : ℝ × ℝ => dφ s p.1 p.2) (d, φ) := by
  have h1 := contAt_lift s (φ := φ) h0
  have h3 := contAt_f_pt (φ := φ) h0 h2
  have h4 := contAt_f'_pt (φ := φ) h0 h2
  unfold dφ
  exact ((h1.mul continuousAt_const).mul h3).add (h1.mul (h4.mul (by fun_prop)))

theorem contAt_u (s : ℂ) {d φ : ℝ} (h0 : 0 < d) (h2 : d < 2 * Real.pi) :
    ContinuousAt (fun p : ℝ × ℝ => u s p.1 p.2) (d, φ) :=
  (contAt_lift s h0).mul (contAt_f_pt h0 h2)

theorem cont_φ {g : ℝ × ℝ → ℂ} {d : ℝ} (hg : ∀ φ : ℝ, ContinuousAt g (d, φ)) :
    Continuous fun φ : ℝ => g (d, φ) := by
  refine continuous_iff_continuousAt.mpr fun φ => ?_
  exact (hg φ).comp (f := fun x : ℝ => (d, x)) (by fun_prop)

/-- Integral de `u` no círculo. -/
noncomputable def K (s : ℂ) (δ : ℝ) : ℂ := I * ∫ φ in (0 : ℝ)..(2 * Real.pi), u s δ φ

theorem u_dois_pi (s : ℂ) (δ : ℝ) :
    u s δ (2 * Real.pi) = cexp (2 * Real.pi * I * s) * (cexp (s * Real.log δ) * f δ) := by
  have hpt : pt δ (2 * Real.pi) = δ := by
    simp [pt]
  rw [u, hpt, lift, mul_add, Complex.exp_add]; push_cast; ring_nf

theorem u_zero (s : ℂ) (δ : ℝ) : u s δ 0 = cexp (s * Real.log δ) * f δ := by
  simp [u, pt, lift]

theorem deriv_K (s : ℂ) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) :
    HasDerivAt (K s) ((cexp (2 * Real.pi * I * s) - 1) * ((δ : ℂ) ^ (s - 1) * f δ)) δ := by
  set ε := min δ (2 * Real.pi - δ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; have := lt_min h0 (sub_pos.mpr h2); linarith
  have hεδ : ε < δ := by rw [hε]; have := min_le_left δ (2 * Real.pi - δ); linarith
  have hε2 : δ + ε < 2 * Real.pi := by rw [hε]; have := min_le_right δ (2 * Real.pi - δ); linarith
  set S : Set ℝ := Icc (δ - ε) (δ + ε) with hS
  have hSn : S ∈ 𝓝 δ := Icc_mem_nhds (by linarith) (by linarith)
  have hSin : ∀ d ∈ S, 0 < d ∧ d < 2 * Real.pi := fun d hd => ⟨by linarith [hd.1], by linarith [hd.2]⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => dδ s p.1 p.2) (fun p hp => (contAt_dδ s (hSin p.1 hp.1).1 (hSin p.1 hp.1).2).continuousWithinAt)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 2 * Real.pi)
    (F := fun d φ => u s d φ) (F' := fun d φ => dδ s d φ) (x₀ := δ) (bound := fun _ => B) hSn
    (Filter.eventually_of_mem hSn fun d hd =>
      (cont_φ fun φ => contAt_u s (hSin d hd).1 (hSin d hd).2).aestronglyMeasurable)
    ((cont_φ fun φ => contAt_u s h0 h2).intervalIntegrable _ _)
    ((cont_φ fun φ => contAt_dδ s h0 h2).aestronglyMeasurable)
    (Eventually.of_forall fun φ hφ d hd => by
      have hφ' : φ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        rw [uIoc_of_le (by positivity)] at hφ; exact Ioc_subset_Icc_self hφ
      exact hB (d, φ) ⟨hd, hφ'⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun φ _ d hd => hasDerivAt_u_δ s (hSin d hd).1 (hSin d hd).2 φ)
  have hd := hmain.2.const_mul I
  refine hd.congr_deriv ?_
  -- I * ∫ dδ = (1/δ) ∫ dφ = (1/δ)(u 2π − u 0)
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hrel : ∀ φ, dδ s δ φ = (I * δ)⁻¹ * dφ s δ φ := by
    intro φ; rw [dφ_eq s h0 φ]; field_simp
  simp_rw [hrel, intervalIntegral.integral_const_mul]
  rw [integral_eq_sub_of_hasDerivAt (fun φ _ => hasDerivAt_u_φ s h0 h2 φ)
    ((cont_φ fun φ => contAt_dφ s h0 h2).intervalIntegrable _ _), u_dois_pi, u_zero]
  have hcp : (δ : ℂ) ^ (s - 1) = cexp (s * Real.log δ) * (δ : ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ hδc, Complex.cpow_one, Complex.cpow_def_of_ne_zero hδc,
      ← Complex.ofReal_log h0.le, div_eq_mul_inv, mul_comm (Complex.ofReal _ : ℂ) s]
  rw [hcp]; field_simp


/-- Integrando real: `x^{s−1}/(eˣ − 1)`. -/
noncomputable def g (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (s - 1) * f x

theorem f_real {x : ℝ} : f x = ((Real.exp x - 1)⁻¹ : ℝ) := by
  simp [f, ← Complex.ofReal_exp]

theorem norm_f_real {x : ℝ} (hx : 0 < x) : ‖f x‖ ≤ x⁻¹ := by
  have h1 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have h2 : 0 < Real.exp x - 1 := by linarith
  rw [f_real, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h2.le)]
  exact inv_anti₀ hx h1

theorem norm_g {s : ℂ} {x : ℝ} (hx : 0 < x) : ‖g s x‖ ≤ x ^ (s.re - 2) := by
  rw [g, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  have : x ^ (s.re - 2) = x ^ ((s - 1).re) * x⁻¹ := by
    rw [show s.re - 2 = (s - 1).re - 1 by simp; ring, Real.rpow_sub_one hx.ne', div_eq_mul_inv]
  rw [this]
  exact mul_le_mul_of_nonneg_left (norm_f_real hx) (by positivity)

theorem contAt_g (s : ℂ) {x : ℝ} (hx : 0 < x) : ContinuousAt (g s) x := by
  have h1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (s - 1)) x :=
    (continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx.ne')).comp (f := fun y : ℝ => y) continuousAt_id
  have hne : cexp (x : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_exp]; exact_mod_cast (sub_pos.mpr (by linarith [Real.add_one_lt_exp hx.ne'] : (1:ℝ) < Real.exp x)).ne'
  have h2 : ContinuousAt (fun y : ℝ => f y) x := by
    unfold f; fun_prop (disch := exact hne)
  exact h1.mul h2

theorem intInt_g {s : ℂ} (hs : 1 < s.re) {b : ℝ} (hb : 0 < b) : IntervalIntegrable (g s) volume 0 b := by
  refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) (r := s.re - 2) (by linarith)).mono_fun ?_ ?_
  · rw [uIoc_of_le hb.le]
    exact (ContinuousOn.aestronglyMeasurable (fun x hx => (contAt_g s hx.1).continuousWithinAt) measurableSet_Ioc)
  · rw [uIoc_of_le hb.le]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
    show ‖g s x‖ ≤ ‖x ^ (s.re - 2)‖
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    exact norm_g hx.1

noncomputable def J (s : ℂ) (δ : ℝ) : ℂ := ∫ x in (0 : ℝ)..δ, g s x

theorem deriv_J {s : ℂ} (hs : 1 < s.re) {δ : ℝ} (h0 : 0 < δ) : HasDerivAt (J s) (g s δ) δ :=
  intervalIntegral.integral_hasDerivAt_right (intInt_g hs h0)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (fun x hx => (contAt_g s hx).continuousWithinAt) δ h0)
    (contAt_g s h0)

theorem tendsto_J {s : ℂ} (hs : 1 < s.re) : Tendsto (J s) (𝓝[>] 0) (𝓝 0) := by
  have hσ : 0 < s.re - 1 := by linarith
  have hlim : Tendsto (fun δ : ℝ => δ ^ (s.re - 1) / (s.re - 1)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (s.re - 1) (Or.inr hσ.le)).tendsto.div_const (s.re - 1))
    rw [Real.zero_rpow hσ.ne', zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  calc ‖J s δ‖ ≤ ∫ x in (0 : ℝ)..δ, x ^ (s.re - 2) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hδ.le
          (Eventually.of_forall fun x hx => norm_g hx.1) ?_
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    _ = δ ^ (s.re - 1) / (s.re - 1) := by
        rw [integral_rpow (Or.inl (by linarith))]
        rw [show s.re - 2 + 1 = s.re - 1 by ring, Real.zero_rpow hσ.ne', sub_zero]

theorem norm_f_pequeno {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2) : ‖f z‖ ≤ 2 / ‖z‖ := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := z) (by linarith)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have h2 : ‖z‖ / 2 ≤ ‖cexp z - 1‖ := by
    have := norm_sub_le (cexp z - 1) (cexp z - 1 - z)
    have e : cexp z - 1 - (cexp z - 1 - z) = z := by ring
    rw [e] at this
    nlinarith
  rw [f, norm_inv, show (2 : ℝ) / ‖z‖ = (‖z‖ / 2)⁻¹ by rw [inv_div]]
  exact inv_anti₀ (by positivity) h2

theorem norm_lift (s : ℂ) {δ : ℝ} (h0 : 0 < δ) (φ : ℝ) :
    ‖lift s δ φ‖ = δ ^ s.re * Real.exp (-(s.im * φ)) := by
  rw [lift, Complex.norm_exp, Real.rpow_def_of_pos h0, ← Real.exp_add]
  congr 1
  simp [Complex.mul_re]; ring

theorem tendsto_K (s : ℂ) (hs : 1 < s.re) : Tendsto (K s) (𝓝[>] 0) (𝓝 0) := by
  have hσ : 0 < s.re - 1 := by linarith
  set C := 2 * Real.exp (2 * Real.pi * |s.im|) with hC
  have hlim : Tendsto (fun δ : ℝ => C * δ ^ (s.re - 1) * |2 * Real.pi - 0|) (𝓝[>] 0) (𝓝 0) := by
    have := (((Real.continuousAt_rpow_const 0 (s.re - 1) (Or.inr hσ.le)).tendsto.const_mul C).mul_const
      |2 * Real.pi - 0|)
    rw [Real.zero_rpow hσ.ne', mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  have hhalf : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hhalf] with δ hδ
  rw [K, norm_mul, Complex.norm_I, one_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ => ?_
  rw [uIoc_of_le (by positivity)] at hφ
  have hδ0 := hδ.1
  have hpt0 : pt δ φ ≠ 0 := by
    intro h; have := norm_pt δ φ hδ0.le; rw [h, norm_zero] at this; linarith
  rw [u, norm_mul, norm_lift s hδ0]
  have hf := norm_f_pequeno hpt0 (by rw [norm_pt δ φ hδ0.le]; linarith [hδ.2])
  rw [norm_pt δ φ hδ0.le] at hf
  have he : Real.exp (-(s.im * φ)) ≤ Real.exp (2 * Real.pi * |s.im|) := by
    apply Real.exp_le_exp.mpr
    have h1 : -(s.im * φ) ≤ |s.im| * φ := by
      have := neg_abs_le s.im; nlinarith [hφ.1]
    have h2 : |s.im| * φ ≤ |s.im| * (2 * Real.pi) := mul_le_mul_of_nonneg_left hφ.2 (abs_nonneg _)
    linarith
  have hr : δ ^ s.re = δ ^ (s.re - 1) * δ := by
    rw [Real.rpow_sub_one hδ0.ne']; field_simp
  calc δ ^ s.re * Real.exp (-(s.im * φ)) * ‖f (pt δ φ)‖
      ≤ δ ^ s.re * Real.exp (2 * Real.pi * |s.im|) * (2 / δ) := by
        gcongr
    _ = C * δ ^ (s.re - 1) := by rw [hr, hC]; field_simp


/-- **Círculo de Hankel = salto no corte.** Para `Re s > 1` e `0 < δ < 2π`,
`i ∫₀^{2π} (δe^{iφ})^s f(δe^{iφ}) dφ = (e^{2πis} − 1) ∫₀^δ x^{s−1} f(x) dx`. -/
theorem circulo_eq_salto {s : ℂ} (hs : 1 < s.re) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) :
    K s δ = (cexp (2 * Real.pi * I * s) - 1) * J s δ := by
  set c := cexp (2 * Real.pi * I * s) - 1
  set D : ℝ → ℂ := fun d => K s d - c * J s d with hD
  have hderD : ∀ d, 0 < d → d < 2 * Real.pi → HasDerivAt D 0 d := by
    intro d hd0 hd2
    have := (deriv_K s hd0 hd2).sub ((deriv_J hs hd0).const_mul c)
    refine this.congr_deriv ?_
    rw [g]; ring
  have hconst : ∀ a, 0 < a → a < δ → D δ = D a := by
    intro a ha0 haδ
    have := constant_of_has_deriv_right_zero (f := D) (a := a) (b := δ)
      (fun x hx => (hderD x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
      (fun x hx => (hderD x (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt)
    exact this δ ⟨haδ.le, le_rfl⟩
  have hlimD : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_K s hs).sub ((tendsto_J hs).const_mul c)
    simpa [hD] using this
  have hev : (fun _ : ℝ => D δ) =ᶠ[𝓝[>] 0] D := by
    filter_upwards [Ioo_mem_nhdsGT h0] with a ha using hconst a ha.1 ha.2
  have : D δ = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlimD
  have h := this
  simp only [hD] at h
  exact sub_eq_zero.mp h


theorem integrableOn_g {s : ℂ} (hs : 1 < s.re) : IntegrableOn (g s) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (intInt_g hs one_pos)
  · have hG := (Real.GammaIntegral_convergent (s := s.re) (by linarith)).mono_set (Ioi_subset_Ioi zero_le_one)
    have hG' := hG.const_mul (1 - Real.exp (-1))⁻¹
    refine Integrable.mono' hG' ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable (fun x hx => (contAt_g s (by linarith [mem_Ioi.mp hx])).continuousWithinAt)
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : 1 < x) => ?_)
      have hx0 : 0 < x := by linarith
      have hq : 0 < 1 - Real.exp (-1) := by
        have := Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num); linarith
      rw [g, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, f_real, Complex.norm_real]
      have h2 : 0 < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx0.ne']
      rw [Real.norm_of_nonneg (inv_nonneg.mpr h2.le)]
      have hb : (Real.exp x - 1)⁻¹ ≤ (1 - Real.exp (-1))⁻¹ * Real.exp (-x) := by
        rw [show (1 - Real.exp (-1))⁻¹ * Real.exp (-x) = ((1 - Real.exp (-1)) * Real.exp x)⁻¹ by
          rw [mul_inv, Real.exp_neg x]]
        apply inv_anti₀ (by positivity)
        have : 1 ≤ Real.exp x * Real.exp (-1) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        nlinarith [Real.exp_pos x]
      calc x ^ (s - 1).re * (Real.exp x - 1)⁻¹ ≤ x ^ (s - 1).re * ((1 - Real.exp (-1))⁻¹ * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (1 - Real.exp (-1))⁻¹ * (Real.exp (-x) * x ^ (s.re - 1)) := by simp; ring

/-- **Representação de Hankel** (para `Re s > 1`, `0 < δ < 2π`):
círculo + `(e^{2πis} − 1)·∫_δ^∞ x^{s−1}/(eˣ−1) dx = (e^{2πis} − 1)·Γ(s)·ζ(s)`. -/
theorem hankel_repr {s : ℂ} (hs : 1 < s.re) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) :
    K s δ + (cexp (2 * Real.pi * I * s) - 1) * ∫ x in Ioi δ, g s x =
      (cexp (2 * Real.pi * I * s) - 1) * (Gamma s * riemannZeta s) := by
  rw [circulo_eq_salto hs h0 h2, ← mul_add, ATK.RHIntegralBose.gamma_mul_zeta hs]
  congr 1
  have hsplit : ∫ x in Ioi (0 : ℝ), g s x = (∫ x in Ioc 0 δ, g s x) + ∫ x in Ioi δ, g s x := by
    rw [← Ioc_union_Ioi_eq_Ioi h0.le]
    exact setIntegral_union (Set.disjoint_left.mpr fun x hx hx' => by simp at hx hx'; linarith [hx.2])
      measurableSet_Ioi ((integrableOn_g hs).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_g hs).mono_set (Ioi_subset_Ioi h0.le))
  have hgx : ∀ x : ℝ, g s x = (x : ℂ) ^ (s - 1) / (Real.exp x - 1) := by
    intro x; rw [g, f, div_eq_mul_inv, Complex.ofReal_exp]
  rw [J, intervalIntegral.integral_of_le h0.le, ← hsplit]
  simp_rw [hgx]

end ATK.RHHankel
