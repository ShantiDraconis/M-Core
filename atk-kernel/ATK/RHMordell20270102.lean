import ATK.RHMellin20270102
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.Liouville

-- Serve a: rh (cota de Gabcke, tijolo 5b: integral de Mordell / termo C₀).

/-! # Integrais sobre retas inclinadas e a integral de Mordell

`e = e^{iπ/4}`; `Lint c φ = ∫_ℝ φ(c + r e) e dr` (reta por `c` na direção `e`).
* `gauss_linha`: `Lint c (e^{iπv² + bv}) = e·e^{ib²/(4π)}`.
* `psi_pos`: `Lint c (e^{iπv²}/v) = πi` para `c > 0` (sem teorema dos resíduos: Fubini + Gauss).
-/

namespace ATK.RHMordell
open Complex Set Filter Topology MeasureTheory

noncomputable def e : ℂ := cexp (Real.pi / 4 * I)

theorem e_sq : e ^ 2 = I := by
  rw [e, ← Complex.exp_nat_mul]; push_cast
  rw [show (2 : ℂ) * (Real.pi / 4 * I) = Real.pi / 2 * I by ring, Complex.exp_mul_I]
  simp [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem e_eq : e = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
  rw [e, show (Real.pi / 4 * I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]

theorem e_re : e.re = Real.sqrt 2 / 2 := by rw [e_eq]; simp
theorem e_im : e.im = Real.sqrt 2 / 2 := by rw [e_eq]; simp
theorem norm_e : ‖e‖ = 1 := by
  rw [e, Complex.norm_exp]; simp

noncomputable def Lint (c : ℂ) (φ : ℂ → ℂ) : ℂ := ∫ r : ℝ, φ (c + r * e) * e

/-- Gauss na reta inclinada. -/
theorem gauss_linha (c b : ℂ) :
    Lint c (fun v => cexp (Real.pi * I * v ^ 2 + b * v)) = e * cexp (I * b ^ 2 / (4 * Real.pi)) := by
  unfold Lint
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : ∀ r : ℝ, cexp (Real.pi * I * (c + r * e) ^ 2 + b * (c + r * e)) * e =
      e * cexp ((-(Real.pi : ℂ)) * r ^ 2 + ((2 * Real.pi * I * c + b) * e) * r +
        (Real.pi * I * c ^ 2 + b * c)) := by
    intro r; rw [mul_comm]; congr 2
    have := e_sq
    linear_combination (Real.pi * I * (r:ℂ) ^ 2) * this + Real.pi * (r:ℂ)^2 * Complex.I_sq
  simp_rw [h, MeasureTheory.integral_const_mul]
  rw [integral_cexp_quadratic (by simp [Real.pi_pos])]
  rw [neg_neg, div_self hpi, Complex.one_cpow, one_mul]
  congr 2
  field_simp
  rw [e_sq]
  linear_combination (4 * Real.pi ^ 2 * c ^ 2 * I + 4 * Real.pi * b * c) * Complex.I_sq

theorem re_mul_e (c r : ℝ) : ((c : ℂ) + r * e) * e = (c : ℂ) * e + r * I := by
  rw [add_mul, mul_assoc, ← sq, e_sq]

theorem re_ve (c r : ℝ) : (((c : ℂ) + r * e) * e).re = c * (Real.sqrt 2 / 2) := by
  rw [re_mul_e]; simp [e_re]

theorem gauss_fator (c : ℝ) (r : ℝ) : cexp (Real.pi * I * ((c : ℂ) + r * e) ^ 2) =
    cexp ((-(Real.pi : ℂ)) * r ^ 2 + (2 * Real.pi * I * c * e) * r + Real.pi * I * c ^ 2) := by
  congr 1
  have := e_sq
  linear_combination (Real.pi * I * (r:ℂ) ^ 2) * this + Real.pi * (r:ℂ)^2 * Complex.I_sq

theorem integrable_gauss_fator (c : ℝ) : Integrable (fun r : ℝ => cexp (Real.pi * I * ((c : ℂ) + r * e) ^ 2)) := by
  simp_rw [gauss_fator]
  exact integrable_cexp_quadratic (b := (Real.pi : ℂ)) (by simp [Real.pi_pos]) _ _

theorem sqrt_quatro_pi_sq : ((Real.pi / (1 / (4 * Real.pi)) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 2 * Real.pi := by
  have h : Real.pi / (1 / (4 * Real.pi)) = (2 * Real.pi) ^ 2 := by
    field_simp; ring
  rw [h, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  push_cast; ring

/-- **Integral de "meio resíduo"**: `∫_{L_c} e^{iπv²}/v dv = πi` para `c > 0`. -/
theorem psi_pos {c : ℝ} (hc : 0 < c) : Lint c (fun v => cexp (Real.pi * I * v ^ 2) / v) = Real.pi * I := by
  unfold Lint
  have hk : 0 < c * (Real.sqrt 2 / 2) := by positivity
  set F : ℝ → ℝ → ℂ := fun r s => e * (cexp (Real.pi * I * ((c : ℂ) + r * e) ^ 2 +
    (-(e * s)) * ((c : ℂ) + r * e)) * e)
  have hv : ∀ r : ℝ, ((c : ℂ) + r * e) ≠ 0 := by
    intro r h; have := re_ve c r; rw [h, zero_mul, Complex.zero_re] at this; linarith
  have h1 : ∀ r : ℝ, cexp (Real.pi * I * ((c : ℂ) + r * e) ^ 2) / ((c : ℂ) + r * e) * e =
      ∫ s in Ioi (0 : ℝ), F r s := by
    intro r
    have ha : (-(((c : ℂ) + r * e) * e)).re < 0 := by rw [Complex.neg_re, re_ve]; linarith
    have hI := integral_exp_mul_complex_Ioi ha 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hI
    have hF : ∀ s : ℝ, F r s = (e * (cexp (Real.pi * I * ((c : ℂ) + r * e) ^ 2) * e)) *
        cexp (-(((c : ℂ) + r * e) * e) * s) := by
      intro s; simp only [F]; rw [Complex.exp_add]; ring_nf
    simp_rw [hF, MeasureTheory.integral_const_mul, hI]
    have he : e ≠ 0 := by rw [← norm_ne_zero_iff, norm_e]; norm_num
    field_simp [hv r, he]
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have g1 := (integrable_gauss_fator c).norm
    have g2 : Integrable (fun s : ℝ => Real.exp (-(c * (Real.sqrt 2 / 2)) * s)) (volume.restrict (Ioi (0 : ℝ))) :=
      exp_neg_integrableOn_Ioi 0 hk |>.congr_fun (fun s _ => by ring_nf) measurableSet_Ioi
    refine (g1.mul_prod g2).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      simp only [F, Function.uncurry]; fun_prop
    · refine Filter.Eventually.of_forall fun ⟨r, s⟩ => le_of_eq ?_
      simp only [F, Function.uncurry, norm_mul, norm_e, one_mul, mul_one, Complex.exp_add, Real.norm_eq_abs,
        abs_norm]
      congr 1
      rw [Complex.norm_exp]
      congr 1
      rw [show (-(e * (s : ℂ)) * ((c : ℂ) + r * e)) = -((((c : ℂ) + r * e) * e) * s) by ring,
        Complex.neg_re, Complex.mul_re, re_ve]
      simp
  simp_rw [h1]
  rw [MeasureTheory.integral_integral_swap hint]
  have h2 : ∀ s : ℝ, ∫ r : ℝ, F r s = I * cexp (-(1 / (4 * Real.pi) : ℂ) * (s : ℂ) ^ 2) := by
    intro s
    simp only [F]
    rw [MeasureTheory.integral_const_mul]
    have := gauss_linha (c : ℂ) (-(e * s))
    unfold Lint at this
    rw [this, ← mul_assoc, ← sq, e_sq]
    congr 2
    rw [neg_sq, mul_pow, e_sq]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    linear_combination (s:ℂ)^2 * Complex.I_sq
  simp_rw [h2]
  rw [MeasureTheory.integral_const_mul, integral_gaussian_complex_Ioi (by simp [Real.pi_pos])]
  rw [show ((Real.pi : ℂ) / (1 / (4 * Real.pi))) = ((Real.pi / (1 / (4 * Real.pi)) : ℝ) : ℂ) by push_cast; ring,
    sqrt_quatro_pi_sq]
  ring


/-- Oddness: `Lint (−c) φ = −Lint c φ` para `φ` ímpar. -/
theorem lint_neg_odd (c : ℝ) {φ : ℂ → ℂ} (hodd : ∀ z, φ (-z) = -φ z) :
    Lint ((-c : ℝ) : ℂ) φ = -Lint (c : ℂ) φ := by
  unfold Lint
  rw [← MeasureTheory.integral_neg, ← integral_neg_eq_self]
  congr 1; ext r
  rw [show (((-c : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * e) = -((c : ℂ) + r * e) by push_cast; ring, hodd]; ring

theorem psi_neg {c : ℝ} (hc : 0 < c) : Lint ((-c : ℝ) : ℂ) (fun v => cexp (Real.pi * I * v ^ 2) / v) = -(Real.pi * I) := by
  rw [lint_neg_odd c (fun z => by simp [neg_sq, neg_div]; ring), psi_pos hc]

/-! ## Invariância da integral por translação da reta -/

def Faixa (a b : ℝ) : Set ℂ := {z | a < z.re - z.im ∧ z.re - z.im < b}

theorem isOpen_faixa (a b : ℝ) : IsOpen (Faixa a b) :=
  (isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ => z.re - z.im)).inter
    (isOpen_lt (by fun_prop : Continuous fun z : ℂ => z.re - z.im) continuous_const)

theorem pt_im (c r : ℝ) : ((c : ℂ) + r * e).im = r * (Real.sqrt 2 / 2) := by simp [e_im, e_re]
theorem pt_reim (c r : ℝ) : ((c : ℂ) + r * e).re - ((c : ℂ) + r * e).im = c := by simp [e_im, e_re]

theorem sq_ge_of_near {y w ρ : ℝ} (h : |w - y| ≤ ρ) : y ^ 2 / 2 - 2 * ρ ^ 2 ≤ w ^ 2 := by
  have h2 : |y * (w - y)| ≤ |y| * ρ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg y)
  nlinarith [sq_nonneg (|y| - 2 * ρ), sq_abs y, neg_abs_le (y * (w - y)), sq_nonneg (w - y)]

theorem closedBall_sub_faixa {a' b' x ρ : ℝ} (h1 : a' < x - 2 * ρ) (h2 : x + 2 * ρ < b') (r : ℝ) :
    Metric.closedBall ((x : ℂ) + r * e) ρ ⊆ Faixa a' b' := by
  intro w hw
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have hre := (Complex.abs_re_le_norm (w - ((x : ℂ) + r * e))).trans hw
  have him := (Complex.abs_im_le_norm (w - ((x : ℂ) + r * e))).trans hw
  rw [Complex.sub_re] at hre; rw [Complex.sub_im] at him
  have := pt_reim x r
  have := abs_le.mp hre; have := abs_le.mp him
  show a' < w.re - w.im ∧ w.re - w.im < b'
  constructor <;> linarith

theorem cauchy_bound {φ : ℂ → ℂ} {a' b' C κ ρ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ φ (Faixa a' b'))
    (hB : ∀ z ∈ Faixa a' b', ‖φ z‖ ≤ C * Real.exp (-κ * z.im ^ 2)) {z : ℂ}
    (hz : Metric.closedBall z ρ ⊆ Faixa a' b') :
    ‖deriv φ z‖ ≤ C * Real.exp (2 * κ * ρ ^ 2) * Real.exp (-(κ / 2) * z.im ^ 2) / ρ := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hρ.ne']; exact hd.mono hz
  · intro w hw
    have hw' := hz (Metric.sphere_subset_closedBall hw)
    refine (hB w hw').trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    have : |w.im - z.im| ≤ ρ := by
      rw [← Complex.sub_im]; refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
      exact mem_sphere_iff_norm.mp hw
    have := sq_ge_of_near this
    nlinarith


theorem tendsto_gauss (C k : ℝ) (hk : 0 < k) (l : Filter ℝ) (hl : Tendsto (fun r : ℝ => r ^ 2) l atTop) :
    Tendsto (fun r : ℝ => C * Real.exp (-k * r ^ 2)) l (𝓝 0) := by
  have := Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
  simpa using this.const_mul C

theorem sq_atTop : Tendsto (fun r : ℝ => r ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
theorem sq_atBot : Tendsto (fun r : ℝ => r ^ 2) atBot atTop := by
  have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop
  exact this.congr fun r => by simp [neg_sq]

/-- **Translação da reta**: num faixa onde `φ` é holomorfa com decaimento gaussiano em `Im z`,
`Lint c φ` não depende de `c`. -/
theorem lint_const {φ : ℂ → ℂ} {a' b' a b C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) (ha : a' < a) (hb : b < b')
    (hab : a ≤ b) (hd : DifferentiableOn ℂ φ (Faixa a' b'))
    (hB : ∀ z ∈ Faixa a' b', ‖φ z‖ ≤ C * Real.exp (-κ * z.im ^ 2)) :
    Lint (a : ℂ) φ = Lint (b : ℂ) φ := by
  set ρ := min (a - a') (b' - b) / 4 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; apply div_pos (lt_min (by linarith) (by linarith)); norm_num
  have hρa : 4 * ρ ≤ a - a' := by rw [hρdef]; linarith [min_le_left (a - a') (b' - b)]
  have hρb : 4 * ρ ≤ b' - b := by rw [hρdef]; linarith [min_le_right (a - a') (b' - b)]
  have hmem : ∀ x r : ℝ, a' < x - 2 * ρ → x + 2 * ρ < b' → ((x : ℂ) + r * e) ∈ Faixa a' b' := fun x r h1 h2 =>
    closedBall_sub_faixa h1 h2 r (Metric.mem_closedBall_self hρ.le)
  have hbnd : ∀ x r : ℝ, a' < x - 2 * ρ → x + 2 * ρ < b' →
      ‖φ ((x : ℂ) + r * e) * e‖ ≤ C * Real.exp (-(κ / 2) * r ^ 2) := by
    intro x r h1 h2
    rw [norm_mul, norm_e, mul_one]
    refine (hB _ (hmem x r h1 h2)).trans (le_of_eq ?_)
    rw [pt_im]; congr 2
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
  set D := C * Real.exp (2 * κ * ρ ^ 2) / ρ
  have hdbnd : ∀ x r : ℝ, a' < x - 2 * ρ → x + 2 * ρ < b' →
      ‖deriv φ ((x : ℂ) + r * e) * e‖ ≤ D * Real.exp (-(κ / 4) * r ^ 2) := by
    intro x r h1 h2
    rw [norm_mul, norm_e, mul_one]
    refine (cauchy_bound hC hκ hρ hd hB (closedBall_sub_faixa h1 h2 r)).trans (le_of_eq ?_)
    have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    rw [pt_im, mul_pow, h2]
    simp only [D]
    rw [show -(κ / 2) * (r ^ 2 * (1 / 2)) = -(κ / 4) * r ^ 2 by ring]; ring
  have hcont : ∀ x : ℝ, a' < x - 2 * ρ → x + 2 * ρ < b' → Continuous (fun r : ℝ => φ ((x : ℂ) + r * e) * e) :=
    fun x h1 h2 => (hd.continuousOn.comp_continuous (by fun_prop) (fun r => hmem x r h1 h2)).mul continuous_const
  have han := hd.analyticOnNhd (isOpen_faixa a' b')
  have hdcont : ∀ x : ℝ, a' < x - 2 * ρ → x + 2 * ρ < b' →
      Continuous (fun r : ℝ => deriv φ ((x : ℂ) + r * e) * e) :=
    fun x h1 h2 => (han.deriv.continuousOn.comp_continuous (by fun_prop) (fun r => hmem x r h1 h2)).mul
      continuous_const
  have hderφ : ∀ z ∈ Faixa a' b', HasDerivAt φ (deriv φ z) z := fun z hz =>
    (hd.differentiableAt ((isOpen_faixa a' b').mem_nhds hz)).hasDerivAt
  -- derivada de Lint em c
  have hG : ∀ c ∈ Icc a b, HasDerivAt (fun x : ℝ => Lint (x : ℂ) φ) 0 c := by
    intro c hc
    have hin : ∀ x ∈ Metric.ball c ρ, a' < x - 2 * ρ ∧ x + 2 * ρ < b' := by
      intro x hx
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have := abs_lt.mp hx
      constructor <;> linarith [hc.1, hc.2]
    have hc0 := hin c (Metric.mem_ball_self hρ)
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun (x : ℝ) (r : ℝ) => φ ((x : ℂ) + r * e) * e)
      (F' := fun (x : ℝ) (r : ℝ) => deriv φ ((x : ℂ) + r * e) * e) (x₀ := c)
      (bound := fun r => D * Real.exp (-(κ / 4) * r ^ 2)) (Metric.ball_mem_nhds c hρ)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds c hρ) fun x hx =>
        (hcont x (hin x hx).1 (hin x hx).2).aestronglyMeasurable)
      ((integrable_exp_neg_mul_sq (by positivity : 0 < κ / 2)).const_mul C |>.mono'
        (hcont c hc0.1 hc0.2).aestronglyMeasurable (Eventually.of_forall fun r => hbnd c r hc0.1 hc0.2))
      (hdcont c hc0.1 hc0.2).aestronglyMeasurable
      (Eventually.of_forall fun r x hx => hdbnd x r (hin x hx).1 (hin x hx).2)
      ((integrable_exp_neg_mul_sq (by positivity : 0 < κ / 4)).const_mul D)
      (Eventually.of_forall fun r x hx => by
        have hz := hmem x r (hin x hx).1 (hin x hx).2
        have h1 : HasDerivAt (fun w : ℂ => φ (w + r * e) * e) (deriv φ ((x : ℂ) + r * e) * e) (x : ℂ) :=
          ((hderφ _ hz).comp_add_const (x : ℂ) (r * e)).mul_const e
        exact h1.comp_ofReal)
    unfold Lint
    refine hmain.2.congr_deriv ?_
    have hr : ∀ r : ℝ, HasDerivAt (fun r : ℝ => φ ((c : ℂ) + r * e)) (deriv φ ((c : ℂ) + r * e) * e) r := by
      intro r
      have h1 : HasDerivAt (fun w : ℂ => (c : ℂ) + w * e) e (r : ℂ) := by
        simpa using ((hasDerivAt_id (r : ℂ)).mul_const e).const_add (c : ℂ)
      exact ((hderφ _ (hmem c r hc0.1 hc0.2)).comp (r : ℂ) h1).comp_ofReal
    have hlim : ∀ l : Filter ℝ, Tendsto (fun r : ℝ => r ^ 2) l atTop →
        Tendsto (fun r : ℝ => φ ((c : ℂ) + r * e)) l (𝓝 0) := by
      intro l hl
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_)
        (tendsto_gauss C (κ / 2) (by positivity) l hl))
      have := hbnd c r hc0.1 hc0.2; rwa [norm_mul, norm_e, mul_one] at this
    rw [integral_of_hasDerivAt_of_tendsto hr hmain.1 (hlim _ sq_atBot) (hlim _ sq_atTop), sub_zero]
  have hcontG : ContinuousOn (fun x : ℝ => Lint (x : ℂ) φ) (Icc a b) :=
    fun x hx => (hG x hx).continuousAt.continuousWithinAt
  have := constant_of_has_deriv_right_zero hcontG (fun x hx => (hG x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    b ⟨hab, le_rfl⟩
  exact this.symm

end ATK.RHMordell
