import ATK.RHMordell20270102
import ATK.RHRemovivel20270102

-- Serve a: rh (cota de Gabcke, tijolo 5b-ii: integral de Mordell exata, termo C₀).

/-! # Integral de Mordell exata

`f_p(u) = e^{iπu² + 2πipu}/(e^{2πiu} − 1)`, reta `L_{1/2}` de direção `e^{iπ/4}`:
`(1 + e^{−2πip})·∫_{L_{1/2}} f_p = 1 − e^{iπ/4}e^{−iπp²}`. Sem teorema dos resíduos:
o salto entre `L_{−1/2}` e `L_{1/2}` vem de `psi_pos`/`psi_neg` e de `lint_const` aplicado a `f_p − P`,
com `P(u) = e^{iπu²}/(2πiu)` (singularidade removível tratada por `dslope`).
-/

namespace ATK.RHMordellExata
open Complex Set Filter Topology MeasureTheory
open ATK.RHMordell

noncomputable def h (p : ℝ) (u : ℂ) : ℂ := cexp (Real.pi * I * u ^ 2 + 2 * Real.pi * I * p * u)
noncomputable def fM (p : ℝ) (u : ℂ) : ℂ := h p u / (cexp (2 * Real.pi * I * u) - 1)
noncomputable def P (u : ℂ) : ℂ := cexp (Real.pi * I * u ^ 2) / (2 * Real.pi * I * u)
noncomputable def Nf (p : ℝ) (z : ℂ) : ℂ :=
  h p z * (ATK.RHRemovivel.E (2 * Real.pi * I * z))⁻¹ - cexp (Real.pi * I * z ^ 2)
noncomputable def Qf (p : ℝ) (z : ℂ) : ℂ := dslope (Nf p) 0 z / (2 * Real.pi * I)

theorem two_pi_I_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

theorem exp_eq_one_strip {z : ℂ} (hz : z ∈ Faixa (-7/8) (7/8)) (he : cexp (2 * Real.pi * I * z) = 1) : z = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  have hz' : z = n := by
    have := two_pi_I_ne
    apply mul_left_cancel₀ this; rw [hn]; ring
  rw [hz'] at hz ⊢
  obtain ⟨h1, h2⟩ := hz
  simp only [Complex.intCast_re, Complex.intCast_im, sub_zero] at h1 h2
  have : n = 0 := by
    have a1 : (-1 : ℝ) < n := by linarith
    have a2 : (n : ℝ) < 1 := by linarith
    have b1 : -1 < n := by exact_mod_cast a1
    have b2 : n < 1 := by exact_mod_cast a2
    omega
  simp [this]

theorem E_ne_strip {z : ℂ} (hz : z ∈ Faixa (-7/8) (7/8)) : ATK.RHRemovivel.E (2 * Real.pi * I * z) ≠ 0 := by
  by_cases h0 : z = 0
  · rw [h0, mul_zero, ATK.RHRemovivel.E_zero]; exact one_ne_zero
  · have hw : (2 * Real.pi * I * z) ≠ 0 := mul_ne_zero two_pi_I_ne h0
    rw [ATK.RHRemovivel.E_of_ne hw]
    refine div_ne_zero (sub_ne_zero.mpr fun he => h0 (exp_eq_one_strip hz he)) hw

theorem diff_Nf (p : ℝ) : DifferentiableOn ℂ (Nf p) (Faixa (-7/8) (7/8)) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold Nf h
  have hE : DifferentiableAt ℂ (fun z => ATK.RHRemovivel.E (2 * Real.pi * I * z)) z :=
    (ATK.RHRemovivel.differentiable_E _).comp z (by fun_prop)
  exact ((by fun_prop : DifferentiableAt ℂ (fun z => cexp (Real.pi * I * z ^ 2 + 2 * Real.pi * I * p * z)) z).mul
    (hE.inv (E_ne_strip hz))).sub (by fun_prop)

theorem zero_mem_faixa : (0 : ℂ) ∈ Faixa (-7/8) (7/8) := by
  simp only [Faixa, mem_setOf_eq, Complex.zero_re, Complex.zero_im, sub_zero]; norm_num

theorem diff_Qf (p : ℝ) : DifferentiableOn ℂ (Qf p) (Faixa (-7/8) (7/8)) := by
  unfold Qf
  exact ((differentiableOn_dslope ((isOpen_faixa _ _).mem_nhds zero_mem_faixa)).mpr (diff_Nf p)).div_const _

theorem Nf_zero (p : ℝ) : Nf p 0 = 0 := by
  simp [Nf, h, ATK.RHRemovivel.E_zero]

theorem Qf_eq (p : ℝ) {z : ℂ} (hz : z ∈ Faixa (-7/8) (7/8)) (h0 : z ≠ 0) : Qf p z = fM p z - P z := by
  unfold Qf
  rw [dslope_of_ne _ h0, slope_def_field, Nf_zero, sub_zero, sub_zero]
  have hw : (2 * Real.pi * I * z) ≠ 0 := mul_ne_zero two_pi_I_ne h0
  have he : cexp (2 * Real.pi * I * z) - 1 ≠ 0 := sub_ne_zero.mpr fun he => h0 (exp_eq_one_strip hz he)
  unfold Nf fM P
  rw [ATK.RHRemovivel.E_of_ne hw]
  field_simp


/-! ## Cotas gaussianas na faixa -/

theorem norm_h (p : ℝ) (z : ℂ) : ‖h p z‖ = Real.exp (-2 * Real.pi * z.re * z.im - 2 * Real.pi * p * z.im) := by
  unfold h; rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.mul_im, sq]; ring

theorem g0_eq (z : ℂ) : cexp (Real.pi * I * z ^ 2) = h 0 z := by simp [h]

noncomputable def A (p : ℝ) : ℝ := Real.pi * (1 + |p|) ^ 2

theorem expo_bound (p : ℝ) {z : ℂ} (hc : |z.re - z.im| ≤ 1) :
    -2 * Real.pi * z.re * z.im - 2 * Real.pi * p * z.im ≤ A p + -Real.pi * z.im ^ 2 := by
  unfold A
  set c := z.re - z.im
  have hre : z.re = z.im + c := by simp [c]
  have h1 : |c + p| ≤ 1 + |p| := (abs_add_le c p).trans (by linarith)
  have h2 : (c + p) ^ 2 ≤ (1 + |p|) ^ 2 := by
    rw [← sq_abs (c + p)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [hre]
  nlinarith [sq_nonneg (z.im + c + p), Real.pi_pos]

theorem norm_h_le (p : ℝ) {z : ℂ} (hc : |z.re - z.im| ≤ 1) :
    ‖h p z‖ ≤ Real.exp (A p) * Real.exp (-Real.pi * z.im ^ 2) := by
  rw [norm_h, ← Real.exp_add]; exact Real.exp_le_exp.mpr (expo_bound p hc)

theorem A_mono (p : ℝ) : A 0 ≤ A p := by
  unfold A; have := abs_nonneg p; have := Real.pi_pos; simp
  have : (1:ℝ) ≤ (1 + |p|) ^ 2 := by nlinarith
  nlinarith

theorem norm_g0_le (p : ℝ) {z : ℂ} (hc : |z.re - z.im| ≤ 1) :
    ‖cexp (Real.pi * I * z ^ 2)‖ ≤ Real.exp (A p) * Real.exp (-Real.pi * z.im ^ 2) := by
  rw [g0_eq]; refine (norm_h_le 0 hc).trans ?_
  gcongr; exact A_mono p

theorem two_le_exp_pi_half : 2 ≤ Real.exp (Real.pi / 2) := by
  have := Real.add_one_le_exp (Real.pi / 2); linarith [Real.two_le_pi]

theorem norm_inv_exp_sub_one {z : ℂ} (him : 1 / 4 ≤ |z.im|) : ‖(cexp (2 * Real.pi * I * z) - 1)⁻¹‖ ≤ 2 := by
  have hn : ‖cexp (2 * Real.pi * I * z)‖ = Real.exp (-2 * Real.pi * z.im) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  rw [norm_inv]
  rcases le_abs'.mp him with h | h
  · -- im ≤ −1/4: ‖e‖ ≥ 2
    have h2 : 2 ≤ ‖cexp (2 * Real.pi * I * z)‖ := by
      rw [hn]; refine two_le_exp_pi_half.trans (Real.exp_le_exp.mpr ?_); nlinarith [Real.pi_pos]
    have : 1 ≤ ‖cexp (2 * Real.pi * I * z) - 1‖ := by
      have := norm_sub_norm_le (cexp (2 * Real.pi * I * z)) 1; simp at this; linarith
    calc ‖cexp (2 * Real.pi * I * z) - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      _ ≤ 2 := by norm_num
  · -- im ≥ 1/4: ‖e‖ ≤ 1/2
    have h2 : ‖cexp (2 * Real.pi * I * z)‖ ≤ 1 / 2 := by
      rw [hn]
      have : Real.exp (-2 * Real.pi * z.im) ≤ Real.exp (-(Real.pi / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
      rw [Real.exp_neg] at this
      have hp := two_le_exp_pi_half
      have : (Real.exp (Real.pi / 2))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
      linarith
    have h3 : 1 / 2 ≤ ‖cexp (2 * Real.pi * I * z) - 1‖ := by
      have := norm_sub_norm_le 1 (cexp (2 * Real.pi * I * z)); rw [norm_sub_rev] at this; simp at this; linarith
    calc ‖cexp (2 * Real.pi * I * z) - 1‖⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h3
      _ = 2 := by norm_num

theorem norm_P_le {z : ℂ} (hz : 1 / 4 ≤ ‖z‖) : ‖P z‖ ≤ ‖cexp (Real.pi * I * z ^ 2)‖ := by
  unfold P
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  rw [norm_div]
  have h1 : 1 ≤ ‖2 * Real.pi * I * z‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp; nlinarith [Real.two_le_pi]
  exact div_le_self (norm_nonneg _) h1


theorem faixa_sub : Faixa (-3/4) (3/4) ⊆ Faixa (-7/8) (7/8) := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem abs_reim_le {z : ℂ} (hz : z ∈ Faixa (-7/8) (7/8)) : |z.re - z.im| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem norm_ge_of_im {z : ℂ} (h : 1 / 4 ≤ |z.im|) : 1 / 4 ≤ ‖z‖ := h.trans (Complex.abs_im_le_norm z)

/-- Região `|Im z| ≥ 1/4`. -/
theorem Qf_bound_far (p : ℝ) {z : ℂ} (hz : z ∈ Faixa (-7/8) (7/8)) (him : 1 / 4 ≤ |z.im|) :
    ‖Qf p z‖ ≤ 3 * Real.exp (A p) * Real.exp (-Real.pi * z.im ^ 2) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at him; simp at him; norm_num at him
  rw [Qf_eq p hz hz0]
  have hc := abs_reim_le hz
  have h1 : ‖fM p z‖ ≤ 2 * (Real.exp (A p) * Real.exp (-Real.pi * z.im ^ 2)) := by
    unfold fM; rw [div_eq_mul_inv, norm_mul, mul_comm]
    exact mul_le_mul (norm_inv_exp_sub_one him) (norm_h_le p hc) (norm_nonneg _) (by norm_num)
  have h2 := (norm_P_le (norm_ge_of_im him)).trans (norm_g0_le p hc)
  calc ‖fM p z - P z‖ ≤ ‖fM p z‖ + ‖P z‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- Compacto `|Im| ≤ 1/4`, `|Re − Im| ≤ 3/4`. -/
def Kc : Set ℂ := (fun q : ℝ × ℝ => (((q.1 + q.2 : ℝ) : ℂ) + (q.2 : ℂ) * I)) ''
  (Icc (-3/4 : ℝ) (3/4) ×ˢ Icc (-1/4 : ℝ) (1/4))

theorem isCompact_Kc : IsCompact Kc :=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

theorem Kc_sub : Kc ⊆ Faixa (-7/8) (7/8) := by
  rintro _ ⟨q, ⟨⟨h1, h2⟩, _⟩, rfl⟩
  simp only [Faixa, mem_setOf_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
  constructor <;> linarith

theorem mem_Kc {z : ℂ} (hz : z ∈ Faixa (-3/4) (3/4)) (him : |z.im| ≤ 1 / 4) : z ∈ Kc := by
  refine ⟨(z.re - z.im, z.im), ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩,
    ⟨by have := (abs_le.mp him).1; simp only; linarith, (abs_le.mp him).2⟩⟩, ?_⟩
  apply Complex.ext <;> simp

/-- **Cota gaussiana de `Q_p` na faixa**. -/
theorem Qf_bound (p : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Faixa (-3/4) (3/4),
    ‖Qf p z‖ ≤ C * Real.exp (-Real.pi * z.im ^ 2) := by
  obtain ⟨M, hM⟩ := isCompact_Kc.exists_bound_of_continuousOn ((diff_Qf p).continuousOn.mono Kc_sub)
  refine ⟨3 * Real.exp (A p) + |M| * Real.exp (Real.pi / 16), by positivity, fun z hz => ?_⟩
  have hz' := faixa_sub hz
  rcases le_or_gt (1 / 4) |z.im| with him | him
  · refine (Qf_bound_far p hz' him).trans ?_
    have := Real.exp_pos (-Real.pi * z.im ^ 2)
    have h4 : 0 ≤ |M| * Real.exp (Real.pi / 16) * Real.exp (-Real.pi * z.im ^ 2) := by positivity
    rw [add_mul]; linarith
  · have hK := hM z (mem_Kc hz him.le)
    have hsq : z.im ^ 2 ≤ 1 / 16 := by
      have := abs_nonneg z.im; rw [← sq_abs]; nlinarith
    have h1 : 1 ≤ Real.exp (Real.pi / 16) * Real.exp (-Real.pi * z.im ^ 2) := by
      rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith [Real.pi_pos]
    have : ‖Qf p z‖ ≤ |M| * (Real.exp (Real.pi / 16) * Real.exp (-Real.pi * z.im ^ 2)) :=
      hK.trans ((le_abs_self M).trans (le_mul_of_one_le_right (abs_nonneg M) h1))
    have h3 : 0 ≤ 3 * Real.exp (A p) * Real.exp (-Real.pi * z.im ^ 2) := by positivity
    nlinarith

/-- `∫_{L_{−1/2}} Q_p = ∫_{L_{1/2}} Q_p`. -/
theorem lint_Qf (p : ℝ) : Lint ((-1/2 : ℝ) : ℂ) (Qf p) = Lint ((1/2 : ℝ) : ℂ) (Qf p) := by
  obtain ⟨C, hC, hB⟩ := Qf_bound p
  exact lint_const hC Real.pi_pos (by norm_num) (by norm_num) (by norm_num)
    ((diff_Qf p).mono faixa_sub) hB


/-! ## Nas retas `L_{±1/2}` -/

theorem integ_line {φ : ℂ → ℂ} {c C k : ℝ} (hk : 0 < k) (hcont : Continuous fun r : ℝ => φ ((c : ℂ) + r * e))
    (hb : ∀ r : ℝ, ‖φ ((c : ℂ) + r * e)‖ ≤ C * Real.exp (-k * r ^ 2)) :
    Integrable (fun r : ℝ => φ ((c : ℂ) + r * e) * e) :=
  ((integrable_exp_neg_mul_sq hk).const_mul C).mono' (hcont.mul continuous_const).aestronglyMeasurable
    (ae_of_all _ fun r => by rw [norm_mul, norm_e, mul_one]; exact hb r)

theorem im_sq_line (c r : ℝ) : -Real.pi * ((c : ℂ) + r * e).im ^ 2 = -(Real.pi / 2) * r ^ 2 := by
  rw [pt_im, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring

section Linha
variable {c : ℝ} (hc1 : 1 / 2 ≤ |c|) (hc2 : |c| < 3 / 4)
include hc1 hc2

theorem line_mem (r : ℝ) : ((c : ℂ) + r * e) ∈ Faixa (-3/4) (3/4) := by
  have := pt_reim c r
  exact ⟨by rw [this]; linarith [neg_abs_le c], by rw [this]; linarith [le_abs_self c]⟩

theorem line_norm (r : ℝ) : 1 / 4 ≤ ‖(c : ℂ) + r * e‖ := by
  have h := pt_reim c r
  have h1 := Complex.abs_re_le_norm ((c : ℂ) + r * e)
  have h2 := Complex.abs_im_le_norm ((c : ℂ) + r * e)
  have h3 : |c| ≤ |((c : ℂ) + r * e).re| + |((c : ℂ) + r * e).im| := by
    have := abs_sub ((c : ℂ) + r * e).re ((c : ℂ) + r * e).im
    rwa [h] at this
  linarith

theorem line_ne (r : ℝ) : ((c : ℂ) + r * e) ≠ 0 := by
  intro h; have := line_norm hc1 hc2 r; rw [h, norm_zero] at this; norm_num at this

theorem integ_Qf (p : ℝ) : Integrable (fun r : ℝ => Qf p ((c : ℂ) + r * e) * e) := by
  obtain ⟨C, hC, hB⟩ := Qf_bound p
  refine integ_line (C := C) (k := Real.pi / 2) (by positivity) ?_ (fun r => ?_)
  · exact (diff_Qf p).continuousOn.comp_continuous (by fun_prop)
      (fun r => faixa_sub (line_mem hc1 hc2 r))
  · rw [← im_sq_line]; exact hB _ (line_mem hc1 hc2 r)

theorem integ_P : Integrable (fun r : ℝ => P ((c : ℂ) + r * e) * e) := by
  refine integ_line (C := Real.exp (A 0)) (k := Real.pi / 2) (by positivity) ?_ (fun r => ?_)
  · refine continuous_iff_continuousAt.mpr fun r => ?_
    unfold P
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero two_pi_I_ne (line_ne hc1 hc2 r))
  · rw [← im_sq_line]
    exact (norm_P_le (line_norm hc1 hc2 r)).trans
      (norm_g0_le 0 (abs_reim_le (faixa_sub (line_mem hc1 hc2 r))))

theorem integ_fM (p : ℝ) : Integrable (fun r : ℝ => fM p ((c : ℂ) + r * e) * e) := by
  refine ((integ_Qf hc1 hc2 p).add (integ_P hc1 hc2)).congr (ae_of_all _ fun r => ?_)
  simp only [Pi.add_apply]
  rw [Qf_eq p (faixa_sub (line_mem hc1 hc2 r)) (line_ne hc1 hc2 r)]; ring

theorem lint_fM (p : ℝ) : Lint (c : ℂ) (fM p) = Lint (c : ℂ) (Qf p) + Lint (c : ℂ) P := by
  unfold Lint
  rw [← integral_add (integ_Qf hc1 hc2 p) (integ_P hc1 hc2)]
  congr 1; ext r
  rw [Qf_eq p (faixa_sub (line_mem hc1 hc2 r)) (line_ne hc1 hc2 r)]; ring

end Linha

theorem lint_P (c : ℂ) : Lint c P = (2 * Real.pi * I)⁻¹ * Lint c (fun v => cexp (Real.pi * I * v ^ 2) / v) := by
  unfold Lint; rw [← MeasureTheory.integral_const_mul]; congr 1; ext r
  unfold P; simp only [div_eq_mul_inv, mul_inv]; ring

theorem c_half : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ)| ∧ |(1 / 2 : ℝ)| < 3 / 4 := by norm_num [abs_of_pos]
theorem c_mhalf : (1 / 2 : ℝ) ≤ |(-1 / 2 : ℝ)| ∧ |(-1 / 2 : ℝ)| < 3 / 4 := by
  rw [show (-1 / 2 : ℝ) = -(1/2) by ring, abs_neg]; norm_num [abs_of_pos]

/-- **Salto**: `∫_{L_{1/2}} f_p − ∫_{L_{−1/2}} f_p = 1`. -/
theorem salto (p : ℝ) : Lint ((1/2 : ℝ) : ℂ) (fM p) - Lint ((-1/2 : ℝ) : ℂ) (fM p) = 1 := by
  rw [lint_fM c_half.1 c_half.2, lint_fM c_mhalf.1 c_mhalf.2, lint_Qf, lint_P, lint_P,
    psi_pos (by norm_num : (0:ℝ) < 1/2), show ((-1/2 : ℝ) : ℂ) = ((-(1/2) : ℝ) : ℂ) by push_cast; ring,
    psi_neg (by norm_num : (0:ℝ) < 1/2)]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp; ring


/-! ## Equação funcional e valor -/

theorem feq (p : ℝ) {u : ℂ} (hu : cexp (2 * Real.pi * I * u) ≠ 1) :
    fM p u + cexp (-(2 * Real.pi * I * p)) * fM p (u + 1) = -h p u := by
  have hE1 : cexp (2 * Real.pi * I * (u + 1)) = cexp (2 * Real.pi * I * u) := by
    rw [show 2 * Real.pi * I * (u + 1) = 2 * Real.pi * I * u + 2 * Real.pi * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have hh1 : h p (u + 1) = -(h p u * cexp (2 * Real.pi * I * u) * cexp (2 * Real.pi * I * p)) := by
    unfold h
    rw [show Real.pi * I * (u + 1) ^ 2 + 2 * Real.pi * I * p * (u + 1) =
      (Real.pi * I * u ^ 2 + 2 * Real.pi * I * p * u) + 2 * Real.pi * I * u + Real.pi * I +
        2 * Real.pi * I * p by ring]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_add,
      show (Real.pi : ℂ) * I = ↑Real.pi * I from rfl, Complex.exp_pi_mul_I]
    ring
  have hd : cexp (2 * Real.pi * I * u) - 1 ≠ 0 := sub_ne_zero.mpr hu
  unfold fM
  rw [hE1, hh1]
  have hk : cexp (-(2 * Real.pi * I * p)) * cexp (2 * Real.pi * I * p) = 1 := by
    rw [← Complex.exp_add]; simp
  field_simp
  linear_combination (-(h p u * cexp (2 * Real.pi * I * u))) * hk

theorem lint_shift (φ : ℂ → ℂ) : Lint ((-1/2 : ℝ) : ℂ) (fun u => φ (u + 1)) = Lint ((1/2 : ℝ) : ℂ) φ := by
  unfold Lint; congr 1; ext r; congr 2; push_cast; ring

theorem lint_h (p : ℝ) (c : ℂ) : Lint c (h p) = e * cexp (-(Real.pi * I * p ^ 2)) := by
  have := gauss_linha c (2 * Real.pi * I * p)
  unfold h; rw [show (fun u : ℂ => cexp (Real.pi * I * u ^ 2 + 2 * Real.pi * I * p * u)) =
    fun v => cexp (Real.pi * I * v ^ 2 + (2 * Real.pi * I * p) * v) from rfl, this]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  linear_combination (4 * (p:ℂ) ^ 2) * Complex.I_sq

/-- **Integral de Mordell exata**: `(1 + e^{−2πip})·∫_{L_{1/2}} f_p = 1 − e^{iπ/4}·e^{−iπp²}`. -/
theorem mordell (p : ℝ) :
    (1 + cexp (-(2 * Real.pi * I * p))) * Lint ((1/2 : ℝ) : ℂ) (fM p) = 1 - e * cexp (-(Real.pi * I * p ^ 2)) := by
  set k := cexp (-(2 * Real.pi * I * p))
  have hj := salto p
  -- integrar a equação funcional em L_{−1/2}
  have hint1 := integ_fM c_mhalf.1 c_mhalf.2 p
  have hint2 := integ_fM c_half.1 c_half.2 p
  have hF : Lint ((-1/2 : ℝ) : ℂ) (fM p) + k * Lint ((1/2 : ℝ) : ℂ) (fM p) = -Lint ((-1/2 : ℝ) : ℂ) (h p) := by
    rw [← lint_shift]
    unfold Lint
    rw [← MeasureTheory.integral_neg, ← MeasureTheory.integral_const_mul]
    rw [← integral_add hint1]
    · congr 1; ext r
      have hu : cexp (2 * Real.pi * I * (((-1/2 : ℝ) : ℂ) + r * e)) ≠ 1 := fun he =>
        line_ne c_mhalf.1 c_mhalf.2 r (exp_eq_one_strip (faixa_sub (line_mem c_mhalf.1 c_mhalf.2 r)) he)
      have := feq p hu
      linear_combination e * this
    · have h2 : Integrable (fun r : ℝ => fM p (((-1/2 : ℝ) : ℂ) + r * e + 1) * e) := by
        refine hint2.congr (ae_of_all _ fun r => ?_); simp only; congr 2; push_cast; ring
      exact h2.const_mul k
  rw [lint_h] at hF
  linear_combination hF + hj

end ATK.RHMordellExata
