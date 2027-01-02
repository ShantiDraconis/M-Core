import ATK.RHHankel20270102
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.ExpDecay

-- Serve a: rh (cota de Gabcke, tijolo 3c). A representação de Hankel é inteira e vale para todo s ≠ 1.

/-! # Representação de Hankel: continuação a todo `s ≠ 1`

`H δ s := K s δ + (e^{2πis} − 1)·∫_δ^∞ x^{s−1}/(eˣ−1) dx` é inteira em `s` (`0 < δ < 2π`), e
`H δ s = 2πi·e^{iπs}·ζ(s)/Γ(1−s)` para todo `s ≠ 1`, isto é, `ζ(s) = Γ(1−s)e^{−iπs}/(2πi)·H δ s`
fora dos polos de `Γ(1−s)`. É a forma de Riemann do ponto de partida de Riemann–Siegel.
-/

namespace ATK.RHHankel
open Complex Set Filter Topology MeasureTheory intervalIntegral Metric

/-- Expoente do ramo: `log δ + iφ`. -/
noncomputable def w (δ φ : ℝ) : ℂ := (Real.log δ : ℂ) + φ * I

theorem hasDerivAt_u_s (s : ℂ) (δ φ : ℝ) :
    HasDerivAt (fun z => u z δ φ) (w δ φ * u s δ φ) s := by
  have h : HasDerivAt (fun z : ℂ => z * w δ φ) (w δ φ) s := by simpa using (hasDerivAt_id s).mul_const (w δ φ)
  have := h.cexp.mul_const (f (pt δ φ))
  refine this.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · simp only [u, lift, w]; ring
  · exact Eventually.of_forall fun z => by simp [u, lift, w, mul_comm]

theorem differentiable_K {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) : Differentiable ℂ fun s => K s δ := by
  intro s₀
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨Bf, hBf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    (f := fun φ => f (pt δ φ))
    ((cont_φ (g := fun p : ℝ × ℝ => f (pt p.1 p.2)) fun φ => contAt_f_pt h0 h2).continuousOn)
  set W := |Real.log δ| + 2 * Real.pi
  have hw : ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖w δ φ‖ ≤ W := by
    intro φ hφ
    calc ‖w δ φ‖ ≤ ‖(Real.log δ : ℂ)‖ + ‖(φ : ℂ) * I‖ := norm_add_le _ _
      _ = |Real.log δ| + |φ| := by simp
      _ ≤ W := by rw [abs_of_nonneg hφ.1]; linarith [hφ.2]
  set R := ‖s₀‖ + 1
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 2 * Real.pi) (𝕜 := ℂ)
    (F := fun z φ => u z δ φ) (F' := fun z φ => w δ φ * u z δ φ) (x₀ := s₀)
    (bound := fun _ => W * Real.exp (R * W) * Bf) (ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun z => (cont_φ fun φ => contAt_u z h0 h2).aestronglyMeasurable)
    ((cont_φ fun φ => contAt_u s₀ h0 h2).intervalIntegrable _ _)
    (by
      have hwc : Continuous fun φ : ℝ => w δ φ := by unfold w; fun_prop
      exact (hwc.mul (cont_φ fun φ => contAt_u s₀ h0 h2)).aestronglyMeasurable)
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
      calc ‖w δ φ‖ * (‖lift z δ φ‖ * ‖f (pt δ φ)‖) ≤ W * (Real.exp (R * W) * Bf) := by
            have := (norm_nonneg _).trans h3
            gcongr
        _ = W * Real.exp (R * W) * Bf := by ring)
    intervalIntegrable_const
    (Eventually.of_forall fun φ _ z _ => hasDerivAt_u_s z δ φ)
  exact ((hmain.2.const_mul I).differentiableAt)


theorem intOn_rpow_exp (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun x : ℝ => x ^ c * Real.exp (-x)) (Ioi δ) := by
  rcases le_or_gt 0 c with hc | hc
  · have := (Real.GammaIntegral_convergent (s := c + 1) (by linarith)).mono_set (Ioi_subset_Ioi hδ.le)
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right]; ring
  · have hb := ((exp_neg_integrableOn_Ioi δ one_pos).const_mul (δ ^ c))
    refine Integrable.mono' hb ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable (fun x hx => (ContinuousAt.mul
        (Real.continuousAt_rpow_const x c (Or.inl (ne_of_gt (show (0:ℝ) < x by linarith [mem_Ioi.mp hx])))) (by fun_prop)).continuousWithinAt)
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : δ < x) => ?_)
      have hx0 : 0 < x := by linarith
      rw [Real.norm_of_nonneg (by positivity), neg_one_mul]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hδ hx.le hc.le) (Real.exp_pos _).le

theorem norm_f_cauda {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) :
    ‖f x‖ ≤ (1 - Real.exp (-δ))⁻¹ * Real.exp (-x) := by
  have hx0 : 0 < x := by linarith
  have hq : 0 < 1 - Real.exp (-δ) := by
    have := Real.exp_lt_one_iff.mpr (show -δ < 0 by linarith); linarith
  have h2 : 0 < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx0.ne']
  rw [f_real, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h2.le),
    show (1 - Real.exp (-δ))⁻¹ * Real.exp (-x) = ((1 - Real.exp (-δ)) * Real.exp x)⁻¹ by
      rw [mul_inv, Real.exp_neg x]]
  apply inv_anti₀ (by positivity)
  have : 1 ≤ Real.exp x * Real.exp (-δ) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  nlinarith [Real.exp_pos x]

theorem rpow_faixa {x a b : ℝ} (hx : 0 < x) (hab : |a - b| < 1) :
    x ^ (a - 1) ≤ x ^ b + x ^ (b - 2) := by
  have h1 := (abs_lt.mp hab)
  rcases le_or_gt 1 x with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h (show a - 1 ≤ b by linarith)
    linarith [Real.rpow_nonneg hx.le (b - 2)]
  · have := Real.rpow_le_rpow_of_exponent_ge hx h.le (show b - 2 ≤ a - 1 by linarith)
    linarith [Real.rpow_nonneg hx.le b]

theorem abs_log_le {x : ℝ} (hx : 0 < x) : |Real.log x| ≤ x + x⁻¹ := by
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h2
  have : 0 < x⁻¹ := inv_pos.mpr hx
  rw [abs_le]; constructor <;> linarith

theorem hasDerivAt_g_s {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun z => g z x) ((Real.log x : ℂ) * g s x) s := by
  have hc : HasDerivAt (fun y : ℂ => (x : ℂ) ^ y) ((x : ℂ) ^ (s - 1) * Complex.log x) (s - 1) :=
    (hasStrictDerivAt_const_cpow (Or.inl (by exact_mod_cast hx.ne'))).hasDerivAt
  have := (hc.comp s ((hasDerivAt_id s).sub_const 1)).mul_const (f x)
  refine this.congr_deriv ?_
  rw [g, ← Complex.ofReal_log hx.le]; ring

theorem contOn_g (s : ℂ) {δ : ℝ} (hδ : 0 < δ) : ContinuousOn (g s) (Ioi δ) :=
  fun x hx => (contAt_g s (by linarith [mem_Ioi.mp hx])).continuousWithinAt

theorem differentiable_cauda {δ : ℝ} (hδ : 0 < δ) : Differentiable ℂ fun s => ∫ x in Ioi δ, g s x := by
  intro s₀
  set Cf := (1 - Real.exp (-δ))⁻¹
  have hCf : 0 ≤ Cf := by
    have := Real.exp_lt_one_iff.mpr (show -δ < 0 by linarith); exact inv_nonneg.mpr (by linarith)
  set b := s₀.re
  set bound : ℝ → ℝ := fun x => Cf * (x ^ (b + 1) * Real.exp (-x) + 2 * (x ^ (b - 1) * Real.exp (-x)) +
    x ^ (b - 3) * Real.exp (-x))
  have hbound : IntegrableOn bound (Ioi δ) :=
    (((intOn_rpow_exp _ hδ).add ((intOn_rpow_exp _ hδ).const_mul 2)).add (intOn_rpow_exp _ hδ)).const_mul Cf
  have hlogc : ContinuousOn (fun x : ℝ => ((Real.log x : ℝ) : ℂ)) (Ioi δ) := fun x hx =>
    (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log (ne_of_gt (show (0:ℝ) < x by linarith [mem_Ioi.mp hx])))).continuousWithinAt
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi δ)) (𝕜 := ℂ)
    (F := fun z x => g z x) (F' := fun z x => (Real.log x : ℂ) * g z x) (x₀ := s₀) (bound := bound)
    (ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun z => (contOn_g z hδ).aestronglyMeasurable measurableSet_Ioi)
    (by
      refine Integrable.mono' ((intOn_rpow_exp (b - 1) hδ).const_mul Cf)
        ((contOn_g s₀ hδ).aestronglyMeasurable measurableSet_Ioi) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : δ < x) => ?_)
      have hx0 : 0 < x := by linarith
      rw [g, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
      calc x ^ (s₀ - 1).re * ‖f x‖ ≤ x ^ (s₀ - 1).re * (Cf * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left (norm_f_cauda hδ hx.le) (by positivity)
        _ = Cf * (x ^ (b - 1) * Real.exp (-x)) := by simp [b]; ring)
    ((hlogc.mul (contOn_g s₀ hδ)).aestronglyMeasurable measurableSet_Ioi)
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
      have e3 := norm_f_cauda hδ hx.le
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
      calc |Real.log x| * (x ^ (z.re - 1) * ‖f x‖)
          ≤ (x + x⁻¹) * ((x ^ b + x ^ (b - 2)) * (Cf * Real.exp (-x))) := by
            gcongr
        _ = Cf * (((x + x⁻¹) * (x ^ b + x ^ (b - 2))) * Real.exp (-x)) := by ring
        _ = bound x := by rw [hexp]; simp only [bound]; ring))
    hbound
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : δ < x) z _ =>
      hasDerivAt_g_s (by linarith) z))
  exact hmain.2.differentiableAt

/-- Função de Hankel. -/
noncomputable def H (δ : ℝ) (s : ℂ) : ℂ := K s δ + (cexp (2 * Real.pi * I * s) - 1) * ∫ x in Ioi δ, g s x

theorem differentiable_H {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) : Differentiable ℂ (H δ) := by
  unfold H
  exact (differentiable_K h0 h2).add ((by fun_prop : Differentiable ℂ fun s : ℂ => cexp (2 * Real.pi * I * s) - 1).mul
    (differentiable_cauda h0))

/-- Lado direito: `2πi·e^{iπs}·ζ(s)/Γ(1−s)`. -/
noncomputable def Dir (s : ℂ) : ℂ := 2 * Real.pi * I * cexp (Real.pi * I * s) * riemannZeta s * (Gamma (1 - s))⁻¹

theorem differentiableOn_Dir : DifferentiableOn ℂ Dir {1}ᶜ := by
  intro s hs
  have hz : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs
  have hg : DifferentiableAt ℂ (fun s : ℂ => (Gamma (1 - s))⁻¹) s :=
    (differentiable_one_div_Gamma (1 - s)).comp s (by fun_prop)
  unfold Dir
  exact (((by fun_prop : DifferentiableAt ℂ (fun s : ℂ => 2 * Real.pi * I * cexp (Real.pi * I * s)) s).mul hz).mul hg).differentiableWithinAt

theorem reflexao {s : ℂ} (hsin : Complex.sin (Real.pi * s) ≠ 0) (hG : Gamma (1 - s) ≠ 0) :
    (cexp (2 * Real.pi * I * s) - 1) * Gamma s = 2 * Real.pi * I * cexp (Real.pi * I * s) * (Gamma (1 - s))⁻¹ := by
  have hr := Complex.Gamma_mul_Gamma_one_sub s
  have hGs : Gamma s = Real.pi / Complex.sin (Real.pi * s) * (Gamma (1 - s))⁻¹ := by
    rw [← hr]; field_simp
  rw [hGs]
  rw [Complex.sin]
  have e1 : cexp (2 * Real.pi * I * s) = cexp (Real.pi * I * s) * cexp (Real.pi * I * s) := by
    rw [← Complex.exp_add]; ring_nf
  have e3 : cexp (Real.pi * s * I) = cexp (Real.pi * I * s) := by ring_nf
  have e4 : cexp (-(Real.pi * s) * I) = cexp (-(Real.pi * I * s)) := by ring_nf
  have hsin' := hsin
  rw [Complex.sin, e3, e4] at hsin'
  rw [e1, e3, e4]
  have hEE : cexp (Real.pi * I * s) * cexp (-(Real.pi * I * s)) = 1 := by
    rw [← Complex.exp_add]; simp
  generalize cexp (Real.pi * I * s) = E at hEE hsin' ⊢
  generalize cexp (-(Real.pi * I * s)) = E' at hEE hsin' ⊢
  generalize (Gamma (1 - s))⁻¹ = G
  have hden : (E' - E) * I / 2 ≠ 0 := hsin'
  have key : (E * E - 1) * (Real.pi / ((E' - E) * I / 2)) = 2 * Real.pi * I * E := by
    rw [mul_div_assoc', div_eq_iff hden]
    linear_combination (Real.pi : ℂ) * hEE + (-((Real.pi : ℂ) * (E * E' - E * E))) * Complex.I_sq
  rw [← mul_assoc, key]

/-- **Continuação de Hankel.** Para `0 < δ < 2π` e todo `s ≠ 1`:
`H δ s = 2πi·e^{iπs}·ζ(s)/Γ(1−s)`. -/
theorem hankel_todo_s {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) {s : ℂ} (hs : s ≠ 1) : H δ s = Dir s := by
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 1).isPreconnected
  have hHa : AnalyticOnNhd ℂ (H δ) {1}ᶜ := ((differentiable_H h0 h2).differentiableOn).analyticOnNhd isOpen_compl_singleton
  have hDa : AnalyticOnNhd ℂ Dir {1}ᶜ := differentiableOn_Dir.analyticOnNhd isOpen_compl_singleton
  have hz0 : (3 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp; norm_num
  refine hHa.eqOn_of_preconnected_of_eventuallyEq hDa hU hz0 ?_ hs
  filter_upwards [ball_mem_nhds (3 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
  have hre : 5 / 4 < z.re ∧ z.re < 7 / 4 := by
    have h := mem_ball_iff_norm.mp hz
    have := abs_re_le_norm (z - 3 / 2)
    simp at this
    constructor <;> [linarith [(abs_lt.mp (lt_of_le_of_lt this h)).1]; linarith [(abs_lt.mp (lt_of_le_of_lt this h)).2]]
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
    have : z = k := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      apply mul_left_cancel₀ hpi; rw [hk]; ring
    have hk' : z.re = k := by rw [this]; simp
    have h1 : (1 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 2 := by linarith
    have : (1 : ℤ) < k := by exact_mod_cast h1
    have : k < (2 : ℤ) := by exact_mod_cast h2
    omega
  have hG : Gamma (1 - z) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have : z.re = 1 + m := by
      have := congrArg Complex.re hm; simp at this; linarith
    have h1 : (m : ℝ) < 1 := by linarith
    have h2 : (0 : ℝ) < m := by linarith
    have : m < 1 := by exact_mod_cast h1
    have : 0 < m := by exact_mod_cast h2
    omega
  have h1 : 1 < z.re := by linarith
  unfold H Dir
  rw [hankel_repr h1 h0 h2, ← mul_assoc, reflexao hsin hG]; ring

/-- Forma de Riemann: `ζ(s) = Γ(1−s)·e^{−iπs}/(2πi)·H δ s` onde `Γ(1−s) ≠ 0`. -/
theorem zeta_de_hankel {δ : ℝ} (h0 : 0 < δ) (h2 : δ < 2 * Real.pi) {s : ℂ} (hs : s ≠ 1)
    (hG : Gamma (1 - s) ≠ 0) :
    riemannZeta s = Gamma (1 - s) * cexp (-(Real.pi * I * s)) / (2 * Real.pi * I) * H δ s := by
  rw [hankel_todo_s h0 h2 hs, Dir]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_pos.ne', I_ne_zero]
  have he : cexp (-(Real.pi * I * s)) * cexp (Real.pi * I * s) = 1 := by
    rw [← Complex.exp_add]; simp
  have : Gamma (1 - s) * cexp (-(Real.pi * I * s)) / (2 * Real.pi * I) *
      (2 * Real.pi * I * cexp (Real.pi * I * s) * riemannZeta s * (Gamma (1 - s))⁻¹) =
      (cexp (-(Real.pi * I * s)) * cexp (Real.pi * I * s)) * riemannZeta s * (Gamma (1 - s) * (Gamma (1 - s))⁻¹) *
        ((2 * Real.pi * I) / (2 * Real.pi * I)) := by ring
  rw [this, he, mul_inv_cancel₀ hG, div_self hpi]; ring

end ATK.RHHankel
