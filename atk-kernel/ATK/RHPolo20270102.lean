import ATK.RHHankelAnel20270102
import ATK.RHMellin20270102

-- Serve a: rh (cota de Gabcke, tijolo 4b-ii). Contribuição de um par de polos ±2πik.

/-! # Contribuição de um polo `a` no eixo imaginário

`P_a(z) = 1/(z − a)`, `R a s δ = K(P_a) s δ − (e^{2πis} − 1)∫₀^δ x^{s−1}P_a(x) dx`.
Para `δ > |a|` a quantidade `R` não depende de `δ`; para `0 < Re s < 1` vale `−(e^{2πis}−1)∫₀^∞ x^{s−1}/(x−a) dx`;
`R a (s+1) δ = a·R a s δ`. Para o par `±iβ` (`β > 0`, `δ > β`, `1 < Re s < 2`):
`R(iβ) + R(−iβ) = (e^{2πis}−1)·β^{s−1}·Γ((s−1)/2)·Γ((3−s)/2)`.
-/

namespace ATK.RHPolo
open Complex Set Filter Topology MeasureTheory intervalIntegral Metric
open ATK.RHHankel (pt lift norm_pt norm_lift contAt_lift cont_φ)
open ATK.RHHankelGeral (u K g J)
open ATK.RHHankelAnel (Ann)

noncomputable def P (a : ℂ) (z : ℂ) : ℂ := (z - a)⁻¹

noncomputable def c (s : ℂ) : ℂ := cexp (2 * Real.pi * I * s) - 1

noncomputable def R (a s : ℂ) (δ : ℝ) : ℂ := K (P a) s δ - c s * J (P a) s δ

variable {a : ℂ} (ha : a ≠ 0) (hre : a.re = 0)

omit ha hre in
theorem diffOn_P (ρ : ℝ) : DifferentiableOn ℂ (P a) (Ann ‖a‖ ρ) := by
  intro z hz
  have hne : z - a ≠ 0 := by
    intro h; have : z = a := sub_eq_zero.mp h; rw [this] at hz; exact lt_irrefl _ hz.1
  exact ((differentiableAt_id.sub_const a).inv hne).differentiableWithinAt

include hre in
theorem normSq_sub (x : ℝ) : ‖(x : ℂ) - a‖ ^ 2 = x ^ 2 + ‖a‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [hre]; ring

include hre in
theorem norm_sub_ge_a (x : ℝ) : ‖a‖ ≤ ‖(x : ℂ) - a‖ := by
  have h := normSq_sub hre x
  nlinarith [norm_nonneg ((x : ℂ) - a), norm_nonneg a, sq_nonneg x]

include hre in
theorem norm_sub_ge_x (x : ℝ) : |x| ≤ ‖(x : ℂ) - a‖ := by
  have h := normSq_sub hre x
  have : |x| ^ 2 ≤ ‖(x : ℂ) - a‖ ^ 2 := by rw [sq_abs, h]; nlinarith [norm_nonneg a]
  exact pow_le_pow_left₀ (abs_nonneg x) (le_refl _) 2 |> fun _ => (sq_le_sq₀ (abs_nonneg x) (norm_nonneg _)).mp this

include ha hre in
theorem norm_P_le_a (x : ℝ) : ‖P a x‖ ≤ ‖a‖⁻¹ := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [P, norm_inv]; exact inv_anti₀ hapos (norm_sub_ge_a hre x)

include hre in
theorem norm_P_le_x {x : ℝ} (hx : 0 < x) : ‖P a x‖ ≤ x⁻¹ := by
  rw [P, norm_inv]
  have := norm_sub_ge_x hre x
  rw [abs_of_pos hx] at this
  exact inv_anti₀ hx this

include ha hre in
theorem contAt_P_real (x : ℝ) : ContinuousAt (fun y : ℝ => P a y) x := by
  have hne : (x : ℂ) - a ≠ 0 := by
    intro h; have := norm_sub_ge_a hre x; rw [h, norm_zero] at this; exact (norm_pos_iff.mpr ha).not_ge this
  unfold P
  exact (by fun_prop : ContinuousAt (fun y : ℝ => (y : ℂ) - a) x).inv₀ hne

include ha hre in
theorem norm_gP_le {s : ℂ} {x : ℝ} (hx : 0 < x) : ‖g (P a) s x‖ ≤ ‖a‖⁻¹ * x ^ (s.re - 1) := by
  rw [g, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, mul_comm]
  simp only [sub_re, one_re]
  exact mul_le_mul_of_nonneg_right (norm_P_le_a ha hre x) (by positivity)

include ha hre in
theorem intInt_gP {s : ℂ} (hs : 0 < s.re) (b : ℝ) (hb : 0 < b) : IntervalIntegrable (g (P a) s) volume 0 b := by
  refine ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) (r := s.re - 1) (by linarith)).const_mul
    ‖a‖⁻¹).mono_fun ?_ ?_
  · rw [uIoc_of_le hb.le]
    exact (ContinuousOn.aestronglyMeasurable (fun x hx =>
      (ATK.RHHankelGeral.contAt_g_of s hx.1 (contAt_P_real ha hre x)).continuousWithinAt) measurableSet_Ioc)
  · rw [uIoc_of_le hb.le]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
    show ‖g (P a) s x‖ ≤ ‖‖a‖⁻¹ * x ^ (s.re - 1)‖
    exact (norm_gP_le ha hre hx.1).trans (Real.le_norm_self _)

include ha hre in
theorem deriv_JP {s : ℂ} (hs : 0 < s.re) {δ : ℝ} (h0 : 0 < δ) : HasDerivAt (J (P a) s) (g (P a) s δ) δ :=
  intervalIntegral.integral_hasDerivAt_right (intInt_gP ha hre hs δ h0)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      (fun x hx => (ATK.RHHankelGeral.contAt_g_of s hx (contAt_P_real ha hre x)).continuousWithinAt) δ h0)
    (ATK.RHHankelGeral.contAt_g_of s h0 (contAt_P_real ha hre δ))

include ha hre in
/-- `R a s` é constante em `δ > |a|`. -/
theorem R_const {s : ℂ} (hs : 0 < s.re) {δ₁ δ₂ : ℝ} (h1 : ‖a‖ < δ₁) (h12 : δ₁ ≤ δ₂) : R a s δ₂ = R a s δ₁ := by
  have hr : 0 ≤ ‖a‖ := norm_nonneg a
  have hder : ∀ d, ‖a‖ < d → d < δ₂ + 1 → HasDerivAt (R a s) 0 d := by
    intro d hd hd2
    have hK := ATK.RHHankelAnel.deriv_K hr (diffOn_P (a := a) (δ₂ + 1)) s hd hd2
    have hJ := (deriv_JP ha hre hs (hr.trans_lt hd)).const_mul (c s)
    refine (hK.sub hJ).congr_deriv ?_
    rw [g, c]; ring
  have := constant_of_has_deriv_right_zero (f := R a s) (a := δ₁) (b := δ₂)
    (fun x hx => (hder x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
    (fun x hx => (hder x (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt)
  exact this δ₂ ⟨h12, le_rfl⟩

include ha hre in
theorem integrableOn_gP {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : IntegrableOn (g (P a) s) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (intInt_gP ha hre h0 1 one_pos)
  · refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := s.re - 2) (c := 1) (by linarith) one_pos) ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable (fun x hx => (ATK.RHHankelGeral.contAt_g_of s
        (by linarith [mem_Ioi.mp hx]) (contAt_P_real ha hre x)).continuousWithinAt) measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : 1 < x) => ?_)
      have hx0 : 0 < x := by linarith
      rw [g, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
      simp only [sub_re, one_re]
      rw [show s.re - 2 = (s.re - 1) - 1 by ring, Real.rpow_sub_one hx0.ne' (s.re - 1), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (norm_P_le_x hre hx0) (by positivity)

theorem norm_K_P_le {s : ℂ} {δ : ℝ} (hδ : ‖a‖ < δ) :
    ‖K (P a) s δ‖ ≤ δ ^ s.re * Real.exp (2 * Real.pi * |s.im|) * (δ - ‖a‖)⁻¹ * |2 * Real.pi - 0| := by
  have hδ0 : 0 < δ := (norm_nonneg a).trans_lt hδ
  rw [K, norm_mul, Complex.norm_I, one_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ => ?_
  rw [uIoc_of_le (by positivity)] at hφ
  rw [u, norm_mul, norm_lift s hδ0, P, norm_inv]
  have he : Real.exp (-(s.im * φ)) ≤ Real.exp (2 * Real.pi * |s.im|) := by
    apply Real.exp_le_exp.mpr
    have h1 : -(s.im * φ) ≤ |s.im| * φ := by
      have := neg_abs_le s.im; nlinarith [hφ.1]
    have h2 : |s.im| * φ ≤ |s.im| * (2 * Real.pi) := mul_le_mul_of_nonneg_left hφ.2 (abs_nonneg _)
    linarith
  have hd : δ - ‖a‖ ≤ ‖pt δ φ - a‖ := by
    have := norm_sub_norm_le (pt δ φ) a
    rw [norm_pt δ φ hδ0.le] at this; linarith
  have hinv : ‖pt δ φ - a‖⁻¹ ≤ (δ - ‖a‖)⁻¹ := inv_anti₀ (by linarith) hd
  calc δ ^ s.re * Real.exp (-(s.im * φ)) * ‖pt δ φ - a‖⁻¹
      ≤ δ ^ s.re * Real.exp (2 * Real.pi * |s.im|) * (δ - ‖a‖)⁻¹ := by gcongr

include ha hre in
/-- Valor de `R` para `0 < Re s < 1`: `−(e^{2πis}−1)∫₀^∞ x^{s−1}/(x−a) dx`. -/
theorem R_valor {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) {δ : ℝ} (hδ : ‖a‖ < δ) :
    R a s δ = -(c s * ∫ x in Ioi (0 : ℝ), g (P a) s x) := by
  have hKlim : Tendsto (fun d => K (P a) s d) atTop (𝓝 0) := by
    have hA := norm_nonneg a
    set E := Real.exp (2 * Real.pi * |s.im|) * |2 * Real.pi - 0|
    have hlim : Tendsto (fun d : ℝ => 2 * E * d ^ (-(1 - s.re))) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := 1 - s.re) (by linarith)).const_mul (2 * E)
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (2 * ‖a‖ + 1)] with d hd
    have hd0 : 0 < d := by linarith
    have hK := norm_K_P_le (s := s) (show ‖a‖ < d by linarith)
    have h2 : (d - ‖a‖)⁻¹ ≤ 2 * d⁻¹ := by
      rw [show 2 * d⁻¹ = (d / 2)⁻¹ by field_simp]
      exact inv_anti₀ (by linarith) (by linarith)
    have hp : d ^ s.re * d⁻¹ = d ^ (-(1 - s.re)) := by
      rw [show -(1 - s.re) = s.re - 1 by ring, Real.rpow_sub_one hd0.ne', div_eq_mul_inv]
    calc ‖K (P a) s d‖ ≤ d ^ s.re * Real.exp (2 * Real.pi * |s.im|) * (d - ‖a‖)⁻¹ * |2 * Real.pi - 0| := hK
      _ ≤ d ^ s.re * Real.exp (2 * Real.pi * |s.im|) * (2 * d⁻¹) * |2 * Real.pi - 0| := by gcongr
      _ = 2 * E * (d ^ s.re * d⁻¹) := by simp only [E]; ring
      _ = 2 * E * d ^ (-(1 - s.re)) := by rw [hp]
  have hJlim : Tendsto (fun d => J (P a) s d) atTop (𝓝 (∫ x in Ioi (0 : ℝ), g (P a) s x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_gP ha hre h0 h1) tendsto_id
  have hRlim : Tendsto (R a s) atTop (𝓝 (-(c s * ∫ x in Ioi (0 : ℝ), g (P a) s x))) := by
    have := hKlim.sub (hJlim.const_mul (c s))
    simp only [zero_sub] at this
    exact this
  have hev : (fun _ : ℝ => R a s δ) =ᶠ[atTop] R a s := by
    filter_upwards [eventually_ge_atTop δ] with d hd using (R_const ha hre h0 hδ hd).symm
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hRlim


/-! ## Avaliação por Mellin, recorrência e o par `±iβ` -/

/-- `A_β(w) = ∫₀^∞ x^{w−1}/(x² + β²) dx`. -/
noncomputable def A (β : ℝ) (w : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (w - 1) / ((x : ℂ) ^ 2 + (β : ℂ) ^ 2)

theorem intOn_quad {β : ℝ} (hβ : β ≠ 0) {w : ℂ} (h0 : 0 < w.re) (h2 : w.re < 2) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (w - 1) / ((x : ℂ) ^ 2 + (β : ℂ) ^ 2)) (Ioi 0) := by
  have hb2 : 0 < β ^ 2 := by positivity
  have hden : ∀ x : ℝ, ((x : ℂ) ^ 2 + (β : ℂ) ^ 2) = ((x ^ 2 + β ^ 2 : ℝ) : ℂ) := fun x => by push_cast; ring
  have hcont : ∀ x : ℝ, 0 < x → ContinuousAt (fun x : ℝ => (x : ℂ) ^ (w - 1) / ((x : ℂ) ^ 2 + (β : ℂ) ^ 2)) x := by
    intro x hx
    have h1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (w - 1)) x :=
      (continuousAt_ofReal_cpow_const x (w - 1) (Or.inr hx.ne')).comp (f := fun y : ℝ => y) continuousAt_id
    refine h1.div (by fun_prop) ?_
    rw [hden]; exact_mod_cast (by positivity : (0:ℝ) < x ^ 2 + β ^ 2).ne'
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := w.re - 1) (by linarith)).const_mul (β ^ 2)⁻¹)
    refine hi.mono' (ContinuousOn.aestronglyMeasurable (fun x hx => (hcont x hx.1).continuousWithinAt)
      measurableSet_Ioc) ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_))
    have hx0 := hx.1
    rw [norm_div, norm_cpow_eq_rpow_re_of_pos hx0, hden, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]
    simp only [sub_re, one_re]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hb2 (by nlinarith)) (by positivity)
  · refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := w.re - 3) (c := 1) (by linarith) one_pos)
      (ContinuousOn.aestronglyMeasurable (fun x hx => (hcont x (by linarith [mem_Ioi.mp hx])).continuousWithinAt)
        measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : 1 < x) => ?_))
    have hx0 : 0 < x := by linarith
    rw [norm_div, norm_cpow_eq_rpow_re_of_pos hx0, hden, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [sub_re, one_re]
    rw [show x ^ (w.re - 3) = x ^ (w.re - 1) / x ^ (2:ℝ) by rw [← Real.rpow_sub hx0]; ring_nf, Real.rpow_two]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

theorem integral_gP_imag {β : ℝ} (hβ : β ≠ 0) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    ∫ x in Ioi (0 : ℝ), g (P ((β : ℂ) * I)) s x = A β (s + 1) + (β : ℂ) * I * A β s := by
  rw [A, A, ← MeasureTheory.integral_const_mul, ← integral_add (intOn_quad hβ (by simp; linarith) (by simp; linarith))
    ((intOn_quad hβ h0 (by linarith)).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hd : ((x : ℂ) ^ 2 + (β : ℂ) ^ 2) ≠ 0 := by
    have : ((x : ℂ) ^ 2 + (β : ℂ) ^ 2) = ((x ^ 2 + β ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by positivity : (0:ℝ) < x ^ 2 + β ^ 2).ne'
  have hd2 : (x : ℂ) - β * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hfac : ((x : ℂ) ^ 2 + (β : ℂ) ^ 2) = ((x : ℂ) - β * I) * ((x : ℂ) + β * I) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hd3 : (x : ℂ) + β * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [g, P, show s + 1 - 1 = (s - 1) + 1 by ring, Complex.cpow_add _ _ hxc, Complex.cpow_one, hfac]
  field_simp

include ha hre in
/-- **Recorrência**: `R a (s+1) δ = a·R a s δ` (`Re s > 0`, `δ > |a|`). -/
theorem R_rec {s : ℂ} (hs : 0 < s.re) {δ : ℝ} (hδ : ‖a‖ < δ) : R a (s + 1) δ = a * R a s δ := by
  have hδ0 : 0 < δ := (norm_nonneg a).trans_lt hδ
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ0.ne'
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hc : c (s + 1) = c s := by
    rw [c, c, show 2 * Real.pi * I * (s + 1) = 2 * Real.pi * I * s + 2 * Real.pi * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  -- parte do círculo
  have hlift : ∀ φ : ℝ, lift (s + 1) δ φ = lift s δ φ * pt δ φ := by
    intro φ
    rw [ATK.RHHankel.lift, ATK.RHHankel.lift, ATK.RHHankel.pt, add_mul, one_mul, Complex.exp_add, Complex.exp_add,
      show cexp ((Real.log δ : ℝ) : ℂ) = δ by rw [← Complex.ofReal_exp, Real.exp_log hδ0]]
  have hpt : ∀ φ : ℝ, pt δ φ - a ≠ 0 := by
    intro φ h
    have := congrArg (‖·‖) h
    simp only [norm_zero] at this
    have h2 := norm_sub_norm_le (pt δ φ) a
    rw [norm_pt δ φ hδ0.le] at h2
    linarith [norm_nonneg (pt δ φ - a)]
  have hu : ∀ φ : ℝ, u (P a) (s + 1) δ φ = lift s δ φ + a * u (P a) s δ φ := by
    intro φ
    rw [u, u, hlift, P]
    field_simp [hpt φ]
    ring
  have hcontl : Continuous fun φ : ℝ => lift s δ φ := by unfold ATK.RHHankel.lift; fun_prop
  have hcontu : Continuous fun φ : ℝ => u (P a) s δ φ := by
    refine cont_φ (g := fun p : ℝ × ℝ => u (P a) s p.1 p.2) fun φ => ?_
    have hr : 0 ≤ ‖a‖ := norm_nonneg a
    exact (contAt_lift s hδ0).mul (ATK.RHHankelAnel.contAt_F_pt hr (diffOn_P (a := a) (δ + 1)) hδ (by linarith))
  have hlint : I * ∫ φ in (0 : ℝ)..(2 * Real.pi), lift s δ φ = c s * (cexp (s * Real.log δ) / s) := by
    have e : ∀ φ : ℝ, lift s δ φ = cexp (s * Real.log δ) * cexp ((s * I) * φ) := by
      intro φ; rw [ATK.RHHankel.lift, ← Complex.exp_add]; ring_nf
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (by simp [hs0, I_ne_zero])]
    rw [c]; push_cast
    have hI : I ≠ 0 := I_ne_zero
    field_simp
    ring_nf
    rw [Complex.exp_zero]; ring
  have hK : K (P a) (s + 1) δ = c s * (cexp (s * Real.log δ) / s) + a * K (P a) s δ := by
    rw [K, K]
    simp_rw [hu]
    rw [intervalIntegral.integral_add (hcontl.intervalIntegrable _ _) ((hcontu.intervalIntegrable _ _).const_mul a),
      intervalIntegral.integral_const_mul, mul_add, hlint]
    ring
  -- parte real
  have hg : ∀ x : ℝ, 0 < x → g (P a) (s + 1) x = (x : ℂ) ^ (s - 1) + a * g (P a) s x := by
    intro x hx
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hne : (x : ℂ) - a ≠ 0 := by
      intro h; have := norm_sub_ge_a hre x; rw [h, norm_zero] at this; exact (norm_pos_iff.mpr ha).not_ge this
    rw [g, g, P, show s + 1 - 1 = (s - 1) + 1 by ring, Complex.cpow_add _ _ hxc, Complex.cpow_one]
    field_simp
    ring
  have hJ : J (P a) (s + 1) δ = cexp (s * Real.log δ) / s + a * J (P a) s δ := by
    rw [J, J]
    rw [intervalIntegral.integral_congr_ae (g := fun x => (x : ℂ) ^ (s - 1) + a * g (P a) s x)
      (Eventually.of_forall fun x hx => by
        rw [uIoc_of_le hδ0.le] at hx; exact hg x hx.1)]
    rw [intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))
      ((intInt_gP ha hre hs δ hδ0).const_mul a), intervalIntegral.integral_const_mul,
      integral_cpow (Or.inl (by simp; linarith))]
    rw [show s - 1 + 1 = s by ring, Complex.cpow_def_of_ne_zero hδc, ← Complex.ofReal_log hδ0.le,
      Complex.ofReal_zero, Complex.zero_cpow hs0, sub_zero, mul_comm (Complex.ofReal _) s]
  rw [R, R, hK, hJ, hc]
  ring

/-- **Par de polos `±iβ`**: para `β > 0`, `δ > β`, `1 < Re s < 2`:
`R(iβ) s δ + R(−iβ) s δ = (e^{2πis} − 1)·β^{s−1}·Γ((s−1)/2)·Γ(1 − (s−1)/2)`. -/
theorem R_par {β : ℝ} (hβ : 0 < β) {s : ℂ} (h1 : 1 < s.re) (h2 : s.re < 2) {δ : ℝ} (hδ : β < δ) :
    R ((β : ℂ) * I) s δ + R (((-β : ℝ) : ℂ) * I) s δ =
      c s * (β : ℂ) ^ (s - 1) * (Gamma ((s - 1) / 2) * Gamma (1 - (s - 1) / 2)) := by
  set t := s - 1 with ht
  have ht0 : 0 < t.re := by simp [ht]; linarith
  have ht1 : t.re < 1 := by simp [ht]; linarith
  have hs : s = t + 1 := by rw [ht]; ring
  have hβn : β ≠ 0 := hβ.ne'
  have ha1 : ((β : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hβn) I_ne_zero
  have ha2 : (((-β : ℝ) : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast neg_ne_zero.mpr hβn) I_ne_zero
  have hr1 : ((β : ℂ) * I).re = 0 := by simp
  have hr2 : (((-β : ℝ) : ℂ) * I).re = 0 := by simp
  have hn1 : ‖(β : ℂ) * I‖ = β := by simp [abs_of_pos hβ]
  have hn2 : ‖((-β : ℝ) : ℂ) * I‖ = β := by simp [abs_of_pos hβ]
  have hc : c t = c s := by
    rw [c, c, hs, show 2 * Real.pi * I * (t + 1) = 2 * Real.pi * I * t + 2 * Real.pi * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [hs, R_rec ha1 hr1 ht0 (by rw [hn1]; exact hδ), R_rec ha2 hr2 ht0 (by rw [hn2]; exact hδ),
    R_valor ha1 hr1 ht0 ht1 (by rw [hn1]; exact hδ), R_valor ha2 hr2 ht0 ht1 (by rw [hn2]; exact hδ),
    integral_gP_imag hβn ht0 ht1, integral_gP_imag (neg_ne_zero.mpr hβn) ht0 ht1]
  have hA : A (-β) = A β := by funext w; simp [A]
  rw [hA, ← hs, ← hc]
  have hA0 := ATK.RHMellin.mellin_quad hβ ht0 (by linarith)
  rw [← A] at hA0
  rw [hA0]
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβn
  have e : (β : ℂ) ^ t = (β : ℂ) ^ 2 * (β : ℂ) ^ (t - 2) := by
    rw [show t = 2 + (t - 2) by ring, Complex.cpow_add _ _ hβc]; norm_cast; ring_nf
  rw [e]
  push_cast
  linear_combination (-2 * c t * (β : ℂ) ^ 2 * ((β : ℂ) ^ (t - 2) * (1 / 2 * (Gamma (t / 2) * Gamma (1 - t / 2))))) *
    Complex.I_sq

end ATK.RHPolo
