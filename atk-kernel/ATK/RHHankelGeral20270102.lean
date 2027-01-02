import ATK.RHHankelInteira20270102

-- Serve a: rh (cota de Gabcke, tijolo 4a). Círculo de Hankel para F holomorfa no disco furado.

/-! # Contorno de Hankel para uma função geral

Para `F` holomorfa em `{0 < |z| < ρ}`, com `|F(z)| ≤ C/|z|` perto de 0 e `|F(x)| ≤ C/x` em `(0, ρ)`,
e `Re s > 1`, `0 < δ < ρ`: `i∫₀^{2π} exp(s(log δ + iφ))F(δe^{iφ}) dφ = (e^{2πis} − 1)∫₀^δ x^{s−1}F(x) dx`.
Mesma prova do tijolo 3b (#539), agora para `F` qualquer; serve para `e^{−Nz}/(eᶻ−1)` (tijolo 4a) e para os
termos com polos subtraídos (tijolo 4b).
-/

namespace ATK.RHHankelGeral
open Complex Set Filter Topology MeasureTheory intervalIntegral Metric
open ATK.RHHankel (pt lift norm_pt norm_lift contAt_lift cont_φ w intOn_rpow_exp rpow_faixa abs_log_le)

def Dom (ρ : ℝ) : Set ℂ := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < ρ}

theorem isOpen_Dom (ρ : ℝ) : IsOpen (Dom ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem pt_mem {ρ δ : ℝ} (h0 : 0 < δ) (h2 : δ < ρ) (φ : ℝ) : pt δ φ ∈ Dom ρ := by
  refine ⟨?_, ?_⟩ <;> rw [norm_pt δ φ h0.le] <;> assumption

variable (F : ℂ → ℂ)

noncomputable def u (s : ℂ) (δ φ : ℝ) : ℂ := lift s δ φ * F (pt δ φ)

noncomputable def dδ (s : ℂ) (δ φ : ℝ) : ℂ :=
  lift s δ φ * (s / δ) * F (pt δ φ) + lift s δ φ * (deriv F (pt δ φ) * cexp (φ * I))

noncomputable def dφ (s : ℂ) (δ φ : ℝ) : ℂ :=
  lift s δ φ * (s * I) * F (pt δ φ) + lift s δ φ * (deriv F (pt δ φ) * (δ * cexp (φ * I) * I))

noncomputable def K (s : ℂ) (δ : ℝ) : ℂ := I * ∫ φ in (0 : ℝ)..(2 * Real.pi), u F s δ φ

noncomputable def g (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (s - 1) * F x

noncomputable def J (s : ℂ) (δ : ℝ) : ℂ := ∫ x in (0 : ℝ)..δ, g F s x

variable {F} {ρ : ℝ} (hF : DifferentiableOn ℂ F (Dom ρ))
include hF

theorem hasDerivAt_F {z : ℂ} (hz : z ∈ Dom ρ) : HasDerivAt F (deriv F z) z :=
  (hF.differentiableAt ((isOpen_Dom ρ).mem_nhds hz)).hasDerivAt

theorem hasDerivAt_u_δ (s : ℂ) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < ρ) (φ : ℝ) :
    HasDerivAt (fun d => u F s d φ) (dδ F s δ φ) δ := by
  have hlog : HasDerivAt (fun d : ℝ => ((Real.log d : ℝ) : ℂ)) ((δ⁻¹ : ℝ) : ℂ) δ :=
    (Real.hasDerivAt_log h0.ne').ofReal_comp
  have hin : HasDerivAt (fun d : ℝ => s * ((Real.log d : ℂ) + φ * I)) (s * ((δ⁻¹ : ℝ) : ℂ)) δ := by
    simpa using (hlog.add_const ((φ : ℂ) * I)).const_mul s
  have hl : HasDerivAt (fun d => lift s d φ) (lift s δ φ * (s * ((δ⁻¹ : ℝ) : ℂ))) δ := by
    simpa [ATK.RHHankel.lift] using hin.cexp
  have hp : HasDerivAt (fun d : ℝ => pt d φ) (cexp (φ * I)) δ := by
    simpa [ATK.RHHankel.pt] using (hasDerivAt_id δ).ofReal_comp.mul_const (cexp (φ * I))
  have hfc : HasDerivAt (fun d : ℝ => F (pt d φ)) (deriv F (pt δ φ) * cexp (φ * I)) δ :=
    HasDerivAt.comp (h := fun d : ℝ => pt d φ) δ (hasDerivAt_F hF (pt_mem h0 h2 φ)) hp
  exact (hl.mul hfc).congr_deriv (by unfold dδ; push_cast; ring)

theorem hasDerivAt_u_φ (s : ℂ) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < ρ) (φ : ℝ) :
    HasDerivAt (fun p => u F s δ p) (dφ F s δ φ) φ := by
  have hin : HasDerivAt (fun p : ℝ => s * ((Real.log δ : ℂ) + p * I)) (s * I) φ := by
    have := ((hasDerivAt_id φ).ofReal_comp.mul_const I).const_add (Real.log δ : ℂ)
    simpa using this.const_mul s
  have hl : HasDerivAt (fun p => lift s δ p) (lift s δ φ * (s * I)) φ := by
    simpa [ATK.RHHankel.lift] using hin.cexp
  have he : HasDerivAt (fun p : ℝ => cexp (p * I)) (cexp (φ * I) * I) φ := by
    simpa using ((hasDerivAt_id φ).ofReal_comp.mul_const I).cexp
  have hp : HasDerivAt (fun p : ℝ => pt δ p) (δ * (cexp (φ * I) * I)) φ := by
    simpa [ATK.RHHankel.pt] using he.const_mul (δ : ℂ)
  have hfc : HasDerivAt (fun p : ℝ => F (pt δ p)) (deriv F (pt δ φ) * (δ * (cexp (φ * I) * I))) φ :=
    HasDerivAt.comp (h := fun p : ℝ => pt δ p) φ (hasDerivAt_F hF (pt_mem h0 h2 φ)) hp
  exact (hl.mul hfc).congr_deriv (by unfold dφ; ring)

omit hF in
theorem dφ_eq (s : ℂ) {δ : ℝ} (h0 : 0 < δ) (φ : ℝ) : dφ F s δ φ = I * δ * dδ F s δ φ := by
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  simp only [dφ, dδ]; field_simp

theorem contAt_F_pt {d φ : ℝ} (h0 : 0 < d) (h2 : d < ρ) :
    ContinuousAt (fun p : ℝ × ℝ => F (pt p.1 p.2)) (d, φ) := by
  have hc : ContinuousAt F (pt d φ) := (hasDerivAt_F hF (pt_mem h0 h2 φ)).continuousAt
  have hp : ContinuousAt (fun p : ℝ × ℝ => pt p.1 p.2) (d, φ) := by unfold ATK.RHHankel.pt; fun_prop
  exact ContinuousAt.comp (g := F) (f := fun p : ℝ × ℝ => pt p.1 p.2) hc hp

theorem contAt_F'_pt {d φ : ℝ} (h0 : 0 < d) (h2 : d < ρ) :
    ContinuousAt (fun p : ℝ × ℝ => deriv F (pt p.1 p.2)) (d, φ) := by
  have hd := hF.deriv (isOpen_Dom ρ)
  have hc : ContinuousAt (deriv F) (pt d φ) :=
    (hd.differentiableAt ((isOpen_Dom ρ).mem_nhds (pt_mem h0 h2 φ))).continuousAt
  have hp : ContinuousAt (fun p : ℝ × ℝ => pt p.1 p.2) (d, φ) := by unfold ATK.RHHankel.pt; fun_prop
  exact ContinuousAt.comp (g := deriv F) (f := fun p : ℝ × ℝ => pt p.1 p.2) hc hp

theorem contAt_dδ (s : ℂ) {d φ : ℝ} (h0 : 0 < d) (h2 : d < ρ) :
    ContinuousAt (fun p : ℝ × ℝ => dδ F s p.1 p.2) (d, φ) := by
  have h1 := contAt_lift s (φ := φ) h0
  have h3 := contAt_F_pt hF (φ := φ) h0 h2
  have h4 := contAt_F'_pt hF (φ := φ) h0 h2
  have hdiv : ContinuousAt (fun p : ℝ × ℝ => s / (p.1 : ℂ)) (d, φ) := by
    refine continuousAt_const.div (by fun_prop) ?_
    exact_mod_cast h0.ne'
  unfold dδ
  exact ((h1.mul hdiv).mul h3).add (h1.mul (h4.mul (by fun_prop)))

theorem contAt_dφ (s : ℂ) {d φ : ℝ} (h0 : 0 < d) (h2 : d < ρ) :
    ContinuousAt (fun p : ℝ × ℝ => dφ F s p.1 p.2) (d, φ) := by
  have h1 := contAt_lift s (φ := φ) h0
  have h3 := contAt_F_pt hF (φ := φ) h0 h2
  have h4 := contAt_F'_pt hF (φ := φ) h0 h2
  unfold dφ
  exact ((h1.mul continuousAt_const).mul h3).add (h1.mul (h4.mul (by fun_prop)))

theorem contAt_u (s : ℂ) {d φ : ℝ} (h0 : 0 < d) (h2 : d < ρ) :
    ContinuousAt (fun p : ℝ × ℝ => u F s p.1 p.2) (d, φ) :=
  (contAt_lift s h0).mul (contAt_F_pt hF h0 h2)

omit hF in
theorem u_dois_pi (s : ℂ) (δ : ℝ) :
    u F s δ (2 * Real.pi) = cexp (2 * Real.pi * I * s) * (cexp (s * Real.log δ) * F δ) := by
  have hpt : pt δ (2 * Real.pi) = δ := by simp [ATK.RHHankel.pt]
  rw [u, hpt, ATK.RHHankel.lift, mul_add, Complex.exp_add]; push_cast; ring_nf

omit hF in
theorem u_zero (s : ℂ) (δ : ℝ) : u F s δ 0 = cexp (s * Real.log δ) * F δ := by
  simp [u, ATK.RHHankel.pt, ATK.RHHankel.lift]

theorem deriv_K (s : ℂ) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < ρ) :
    HasDerivAt (K F s) ((cexp (2 * Real.pi * I * s) - 1) * ((δ : ℂ) ^ (s - 1) * F δ)) δ := by
  set ε := min δ (ρ - δ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; have := lt_min h0 (sub_pos.mpr h2); linarith
  have hεδ : ε < δ := by rw [hε]; have := min_le_left δ (ρ - δ); linarith
  have hε2 : δ + ε < ρ := by rw [hε]; have := min_le_right δ (ρ - δ); linarith
  set S : Set ℝ := Icc (δ - ε) (δ + ε) with hS
  have hSn : S ∈ 𝓝 δ := Icc_mem_nhds (by linarith) (by linarith)
  have hSin : ∀ d ∈ S, 0 < d ∧ d < ρ := fun d hd => ⟨by linarith [hd.1], by linarith [hd.2]⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => dδ F s p.1 p.2)
    (fun p hp => (contAt_dδ hF s (hSin p.1 hp.1).1 (hSin p.1 hp.1).2).continuousWithinAt)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 2 * Real.pi)
    (F := fun d φ => u F s d φ) (F' := fun d φ => dδ F s d φ) (x₀ := δ) (bound := fun _ => B) hSn
    (Filter.eventually_of_mem hSn fun d hd =>
      (cont_φ fun φ => contAt_u hF s (hSin d hd).1 (hSin d hd).2).aestronglyMeasurable)
    ((cont_φ fun φ => contAt_u hF s h0 h2).intervalIntegrable _ _)
    ((cont_φ fun φ => contAt_dδ hF s h0 h2).aestronglyMeasurable)
    (Eventually.of_forall fun φ hφ d hd => by
      have hφ' : φ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        rw [uIoc_of_le (by positivity)] at hφ; exact Ioc_subset_Icc_self hφ
      exact hB (d, φ) ⟨hd, hφ'⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun φ _ d hd => hasDerivAt_u_δ hF s (hSin d hd).1 (hSin d hd).2 φ)
  have hd := hmain.2.const_mul I
  refine hd.congr_deriv ?_
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hrel : ∀ φ, dδ F s δ φ = (I * δ)⁻¹ * dφ F s δ φ := by
    intro φ; rw [dφ_eq s h0 φ]; field_simp
  simp_rw [hrel, intervalIntegral.integral_const_mul]
  rw [integral_eq_sub_of_hasDerivAt (fun φ _ => hasDerivAt_u_φ hF s h0 h2 φ)
    ((cont_φ fun φ => contAt_dφ hF s h0 h2).intervalIntegrable _ _), u_dois_pi, u_zero]
  have hcp : (δ : ℂ) ^ (s - 1) = cexp (s * Real.log δ) * (δ : ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ hδc, Complex.cpow_one, Complex.cpow_def_of_ne_zero hδc,
      ← Complex.ofReal_log h0.le, div_eq_mul_inv, mul_comm (Complex.ofReal _ : ℂ) s]
  rw [hcp]; field_simp

omit hF in
theorem contAt_g_of (s : ℂ) {x : ℝ} (hx : 0 < x) (hFx : ContinuousAt (fun y : ℝ => F y) x) :
    ContinuousAt (g F s) x := by
  have h1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (s - 1)) x :=
    (continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx.ne')).comp (f := fun y : ℝ => y) continuousAt_id
  exact h1.mul hFx

theorem contAt_F_real {x : ℝ} (h0 : 0 < x) (h2 : x < ρ) : ContinuousAt (fun y : ℝ => F y) x := by
  have hm : (x : ℂ) ∈ Dom ρ := by
    refine ⟨?_, ?_⟩ <;> simp [abs_of_pos h0] <;> linarith
  exact ContinuousAt.comp (g := F) (f := fun y : ℝ => (y : ℂ)) (hasDerivAt_F hF hm).continuousAt
    Complex.continuous_ofReal.continuousAt

omit hF in
theorem hasDerivAt_u_s (s : ℂ) (δ φ : ℝ) :
    HasDerivAt (fun z => u F z δ φ) (w δ φ * u F s δ φ) s := by
  have h : HasDerivAt (fun z : ℂ => z * w δ φ) (w δ φ) s := by simpa using (hasDerivAt_id s).mul_const (w δ φ)
  have := h.cexp.mul_const (F (pt δ φ))
  refine this.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · simp only [u, ATK.RHHankel.lift, w]; ring
  · exact Eventually.of_forall fun z => by simp [u, ATK.RHHankel.lift, w, mul_comm]

theorem differentiable_K {δ : ℝ} (h0 : 0 < δ) (h2 : δ < ρ) : Differentiable ℂ fun s => K F s δ := by
  intro s₀
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨Bf, hBf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    (f := fun φ => F (pt δ φ))
    ((cont_φ (g := fun p : ℝ × ℝ => F (pt p.1 p.2)) fun φ => contAt_F_pt hF h0 h2).continuousOn)
  set W := |Real.log δ| + 2 * Real.pi
  have hw : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖w δ φ‖ ≤ W := by
    intro φ hφ
    calc ‖w δ φ‖ ≤ ‖(Real.log δ : ℂ)‖ + ‖(φ : ℂ) * I‖ := norm_add_le _ _
      _ = |Real.log δ| + |φ| := by simp
      _ ≤ W := by rw [abs_of_nonneg hφ.1]; linarith [hφ.2]
  set R := ‖s₀‖ + 1
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 2 * Real.pi) (𝕜 := ℂ)
    (F := fun z φ => u F z δ φ) (F' := fun z φ => w δ φ * u F z δ φ) (x₀ := s₀)
    (bound := fun _ => W * Real.exp (R * W) * Bf) (ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun z => (cont_φ fun φ => contAt_u hF z h0 h2).aestronglyMeasurable)
    ((cont_φ fun φ => contAt_u hF s₀ h0 h2).intervalIntegrable _ _)
    (by
      have hwc : Continuous fun φ : ℝ => w δ φ := by unfold w; fun_prop
      exact (hwc.mul (cont_φ fun φ => contAt_u hF s₀ h0 h2)).aestronglyMeasurable)
    (Eventually.of_forall fun φ hφ z hz => by
      rw [uIoc_of_le hpi] at hφ
      have hφ' := Ioc_subset_Icc_self hφ
      have hz' : ‖z‖ ≤ R := by
        have := norm_le_norm_add_norm_sub' z s₀
        have h := mem_ball_iff_norm.mp hz
        linarith
      rw [norm_mul, u, norm_mul]
      have h1 := hw φ hφ'
      have h2' : ‖lift z δ φ‖ ≤ Real.exp (R * W) := by
        refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
        rw [norm_mul]
        exact mul_le_mul hz' h1 (norm_nonneg _) (by positivity)
      have h3 := hBf φ hφ'
      calc ‖w δ φ‖ * (‖lift z δ φ‖ * ‖F (pt δ φ)‖) ≤ W * (Real.exp (R * W) * Bf) := by
            have := (norm_nonneg _).trans h3
            gcongr
        _ = W * Real.exp (R * W) * Bf := by ring)
    intervalIntegrable_const
    (Eventually.of_forall fun φ _ z _ => hasDerivAt_u_s (F := F) z δ φ)
  exact ((hmain.2.const_mul I).differentiableAt)



omit hF in
theorem hasDerivAt_g_s {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun z => g F z x) ((Real.log x : ℂ) * g F s x) s := by
  have hc : HasDerivAt (fun y : ℂ => (x : ℂ) ^ y) ((x : ℂ) ^ (s - 1) * Complex.log x) (s - 1) :=
    (hasStrictDerivAt_const_cpow (Or.inl (by exact_mod_cast hx.ne'))).hasDerivAt
  have := (hc.comp s ((hasDerivAt_id s).sub_const 1)).mul_const (F x)
  refine this.congr_deriv ?_
  rw [g, ← Complex.ofReal_log hx.le]; ring

omit hF in
theorem differentiable_cauda {δ : ℝ} (hδ : 0 < δ) {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hcont : ∀ x : ℝ, δ < x → ContinuousAt (fun y : ℝ => F y) x)
    (htail : ∀ x : ℝ, δ ≤ x → ‖F x‖ ≤ Cf * Real.exp (-x)) :
    Differentiable ℂ fun s => ∫ x in Ioi δ, g F s x := by
  intro s₀
  have contOn_g : ∀ z : ℂ, ContinuousOn (g F z) (Ioi δ) := fun z x hx =>
    (contAt_g_of z (by linarith [mem_Ioi.mp hx]) (hcont x hx)).continuousWithinAt
  set b := s₀.re
  set bound : ℝ → ℝ := fun x => Cf * (x ^ (b + 1) * Real.exp (-x) + 2 * (x ^ (b - 1) * Real.exp (-x)) +
    x ^ (b - 3) * Real.exp (-x))
  have hbound : IntegrableOn bound (Ioi δ) :=
    (((intOn_rpow_exp _ hδ).add ((intOn_rpow_exp _ hδ).const_mul 2)).add (intOn_rpow_exp _ hδ)).const_mul Cf
  have hlogc : ContinuousOn (fun x : ℝ => ((Real.log x : ℝ) : ℂ)) (Ioi δ) := fun x hx =>
    (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log (ne_of_gt (show (0:ℝ) < x by linarith [mem_Ioi.mp hx])))).continuousWithinAt
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi δ)) (𝕜 := ℂ)
    (F := fun z x => g F z x) (F' := fun z x => (Real.log x : ℂ) * g F z x) (x₀ := s₀) (bound := bound)
    (ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun z => (contOn_g z).aestronglyMeasurable measurableSet_Ioi)
    (by
      refine Integrable.mono' ((intOn_rpow_exp (b - 1) hδ).const_mul Cf)
        ((contOn_g s₀).aestronglyMeasurable measurableSet_Ioi) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : δ < x) => ?_)
      have hx0 : 0 < x := by linarith
      rw [g, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
      calc x ^ (s₀ - 1).re * ‖F x‖ ≤ x ^ (s₀ - 1).re * (Cf * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left (htail x hx.le) (by positivity)
        _ = Cf * (x ^ (b - 1) * Real.exp (-x)) := by simp [b]; ring)
    ((hlogc.mul (contOn_g s₀)).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : δ < x) z hz => by
      have hx0 : 0 < x := by linarith
      have hzb : |z.re - b| < 1 := by
        have := mem_ball_iff_norm.mp hz
        calc |z.re - b| = |(z - s₀).re| := by simp [b]
          _ ≤ ‖z - s₀‖ := abs_re_le_norm _
          _ < 1 := this
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, g, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (z - 1).re = z.re - 1 := by simp
      rw [hre]
      have e1 := abs_log_le hx0
      have e2 := rpow_faixa hx0 hzb
      have e3 := htail x hx.le
      have hexp : (x + x⁻¹) * (x ^ b + x ^ (b - 2)) = x ^ (b + 1) + 2 * x ^ (b - 1) + x ^ (b - 3) := by
        have hk : ∀ k : ℕ, x ^ ((b - 2) + (k : ℝ)) = x ^ (b - 2) * x ^ k := fun k => by
          rw [Real.rpow_add hx0, Real.rpow_natCast]
        have h3 : x ^ (b + 1) = x ^ (b - 2) * x ^ 3 := by
          rw [← hk 3]; congr 1; push_cast; ring
        have h1 : x ^ (b - 1) = x ^ (b - 2) * x ^ 1 := by
          rw [← hk 1]; congr 1; push_cast; ring
        have h2 : x ^ b = x ^ (b - 2) * x ^ 2 := by
          rw [← hk 2]; congr 1; push_cast; ring
        have hm : x ^ (b - 3) = x ^ (b - 2) * x⁻¹ := by
          rw [show b - 3 = (b - 2) + (-1) by ring, Real.rpow_add hx0, Real.rpow_neg_one]
        rw [h3, h1, h2, hm]; field_simp; ring
      calc |Real.log x| * (x ^ (z.re - 1) * ‖F x‖)
          ≤ (x + x⁻¹) * ((x ^ b + x ^ (b - 2)) * (Cf * Real.exp (-x))) := by
            gcongr
        _ = Cf * (((x + x⁻¹) * (x ^ b + x ^ (b - 2))) * Real.exp (-x)) := by ring
        _ = bound x := by rw [hexp]; simp only [bound]; ring))
    hbound
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : δ < x) z _ =>
      hasDerivAt_g_s (F := F) (by linarith) z))
  exact hmain.2.differentiableAt


variable {C : ℝ} (hreal : ∀ x : ℝ, 0 < x → x < ρ → ‖F x‖ ≤ C / x)
include hreal

omit hF in
theorem norm_g {s : ℂ} {x : ℝ} (hx : 0 < x) (hxρ : x < ρ) : ‖g F s x‖ ≤ C * x ^ (s.re - 2) := by
  rw [g, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  have : C * x ^ (s.re - 2) = x ^ ((s - 1).re) * (C / x) := by
    rw [show s.re - 2 = (s - 1).re - 1 by simp; ring, Real.rpow_sub_one hx.ne']; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (hreal x hx hxρ) (by positivity)

theorem intInt_g {s : ℂ} (hs : 1 < s.re) {b : ℝ} (hb : 0 < b) (hbρ : b < ρ) :
    IntervalIntegrable (g F s) volume 0 b := by
  refine ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) (r := s.re - 2) (by linarith)).const_mul C).mono_fun ?_ ?_
  · rw [uIoc_of_le hb.le]
    exact (ContinuousOn.aestronglyMeasurable (fun x hx =>
      (contAt_g_of s hx.1 (contAt_F_real hF hx.1 (by linarith [hx.2]))).continuousWithinAt) measurableSet_Ioc)
  · rw [uIoc_of_le hb.le]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
    show ‖g F s x‖ ≤ ‖C * x ^ (s.re - 2)‖
    exact (norm_g hreal hx.1 (by linarith [hx.2])).trans (Real.le_norm_self _)

theorem deriv_J {s : ℂ} (hs : 1 < s.re) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < ρ) :
    HasDerivAt (J F s) (g F s δ) δ :=
  intervalIntegral.integral_hasDerivAt_right (intInt_g hF hreal hs h0 h2)
    (ContinuousOn.stronglyMeasurableAtFilter (isOpen_Ioo (a := 0) (b := ρ))
      (fun x hx => (contAt_g_of s hx.1 (contAt_F_real hF hx.1 hx.2)).continuousWithinAt) δ ⟨h0, h2⟩)
    (contAt_g_of s h0 (contAt_F_real hF h0 h2))

theorem tendsto_J {s : ℂ} (hs : 1 < s.re) (hρ : 0 < ρ) : Tendsto (J F s) (𝓝[>] 0) (𝓝 0) := by
  have hσ : 0 < s.re - 1 := by linarith
  have hlim : Tendsto (fun δ : ℝ => C * (δ ^ (s.re - 1) / (s.re - 1))) (𝓝[>] 0) (𝓝 0) := by
    have := (((Real.continuousAt_rpow_const 0 (s.re - 1) (Or.inr hσ.le)).tendsto.div_const (s.re - 1)).const_mul C)
    rw [Real.zero_rpow hσ.ne', zero_div, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ
  calc ‖J F s δ‖ ≤ ∫ x in (0 : ℝ)..δ, C * x ^ (s.re - 2) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hδ.1.le
          (Eventually.of_forall fun x hx => norm_g hreal hx.1 (by linarith [hx.2, hδ.2])) ?_
        exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C
    _ = C * (δ ^ (s.re - 1) / (s.re - 1)) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
        rw [show s.re - 2 + 1 = s.re - 1 by ring, Real.zero_rpow hσ.ne', sub_zero]

variable {r₀ : ℝ} (hr₀ : 0 < r₀) (hsmall : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ r₀ → ‖F z‖ ≤ C / ‖z‖)
include hr₀ hsmall

omit hreal in
theorem tendsto_K (s : ℂ) (hs : 1 < s.re) : Tendsto (K F s) (𝓝[>] 0) (𝓝 0) := by
  have hσ : 0 < s.re - 1 := by linarith
  set E := Real.exp (2 * Real.pi * |s.im|) with hE
  have hlim : Tendsto (fun δ : ℝ => E * C * δ ^ (s.re - 1) * |2 * Real.pi - 0|) (𝓝[>] 0) (𝓝 0) := by
    have := (((Real.continuousAt_rpow_const 0 (s.re - 1) (Or.inr hσ.le)).tendsto.const_mul (E * C)).mul_const
      |2 * Real.pi - 0|)
    rw [Real.zero_rpow hσ.ne', mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hr₀] with δ hδ
  rw [K, norm_mul, Complex.norm_I, one_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ => ?_
  rw [uIoc_of_le (by positivity)] at hφ
  have hδ0 := hδ.1
  rw [u, norm_mul, norm_lift s hδ0]
  have hf := hsmall (pt δ φ) (by rw [norm_pt δ φ hδ0.le]; exact hδ0) (by rw [norm_pt δ φ hδ0.le]; exact hδ.2.le)
  rw [norm_pt δ φ hδ0.le] at hf
  have he : Real.exp (-(s.im * φ)) ≤ E := by
    apply Real.exp_le_exp.mpr
    have h1 : -(s.im * φ) ≤ |s.im| * φ := by
      have := neg_abs_le s.im; nlinarith [hφ.1]
    have h2 : |s.im| * φ ≤ |s.im| * (2 * Real.pi) := mul_le_mul_of_nonneg_left hφ.2 (abs_nonneg _)
    linarith
  have hr : δ ^ s.re = δ ^ (s.re - 1) * δ := by
    rw [Real.rpow_sub_one hδ0.ne']; field_simp
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans hf
    have hδ' : 0 < δ := hδ0
    by_contra h; push Not at h
    have : C / δ < 0 := div_neg_of_neg_of_pos h hδ'
    linarith
  calc δ ^ s.re * Real.exp (-(s.im * φ)) * ‖F (pt δ φ)‖
      ≤ δ ^ s.re * E * (C / δ) := by gcongr
    _ = E * C * δ ^ (s.re - 1) := by rw [hr]; field_simp

/-- **Círculo = salto, caso geral.** -/
theorem circulo_eq_salto {s : ℂ} (hs : 1 < s.re) {δ : ℝ} (h0 : 0 < δ) (h2 : δ < ρ) :
    K F s δ = (cexp (2 * Real.pi * I * s) - 1) * J F s δ := by
  have hρ : 0 < ρ := h0.trans h2
  set c := cexp (2 * Real.pi * I * s) - 1
  set D : ℝ → ℂ := fun d => K F s d - c * J F s d with hD
  have hderD : ∀ d, 0 < d → d < ρ → HasDerivAt D 0 d := by
    intro d hd0 hd2
    have := (deriv_K hF s hd0 hd2).sub ((deriv_J hF hreal hs hd0 hd2).const_mul c)
    refine this.congr_deriv ?_
    rw [g]; ring
  have hconst : ∀ a, 0 < a → a < δ → D δ = D a := by
    intro a ha0 haδ
    have := constant_of_has_deriv_right_zero (f := D) (a := a) (b := δ)
      (fun x hx => (hderD x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
      (fun x hx => (hderD x (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt)
    exact this δ ⟨haδ.le, le_rfl⟩
  have hlimD : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_K hF hr₀ hsmall s hs).sub ((tendsto_J hF hreal hs hρ).const_mul c)
    simpa [hD] using this
  have hev : (fun _ : ℝ => D δ) =ᶠ[𝓝[>] 0] D := by
    filter_upwards [Ioo_mem_nhdsGT h0] with a ha using hconst a ha.1 ha.2
  have : D δ = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlimD
  simp only [hD] at this
  exact sub_eq_zero.mp this

end ATK.RHHankelGeral
