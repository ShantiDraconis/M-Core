import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

-- Serve a: rh (cota de Gabcke, tijolo 4b-i). Mellin de 1/(1+u).

/-! # Transformada de Mellin de `1/(1+u)`

Para `0 < Re s < 1`: `∫₀^∞ u^{s−1}/(1+u) du = Γ(s)Γ(1−s) = π/sin(πs)`.
Prova por Fubini: `1/(1+u) = ∫₀^∞ e^{−(1+u)t} dt`, troca da ordem e duas integrais de Γ.
A Mathlib do pino não tem esta identidade.
-/

namespace ATK.RHMellin
open Complex Set Filter Topology MeasureTheory

theorem integral_exp_neg_mul {b : ℝ} (hb : 0 < b) : ∫ t in Ioi (0 : ℝ), Real.exp (-(b * t)) = 1 / b := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := b) one_pos hb
  simpa using this

theorem integral_cexp_neg_mul {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), cexp (-((b * t : ℝ) : ℂ)) = ((1 / b : ℝ) : ℂ) := by
  rw [← integral_exp_neg_mul hb]
  calc ∫ t in Ioi (0 : ℝ), cexp (-((b * t : ℝ) : ℂ))
      = ∫ t in Ioi (0 : ℝ), ((Real.exp (-(b * t)) : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [Complex.ofReal_exp, Complex.ofReal_neg]
    _ = _ := integral_ofReal

/-- Núcleo de Fubini. -/
noncomputable def k (s : ℂ) (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) ^ (s - 1) * cexp (-(((1 + p.1) * p.2 : ℝ) : ℂ))

theorem norm_k (s : ℂ) {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ‖k s (u, t)‖ = u ^ (s.re - 1) * Real.exp (-((1 + u) * t)) := by
  rw [k, norm_mul, norm_cpow_eq_rpow_re_of_pos hu, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  simp

theorem measurable_k (s : ℂ) : Measurable (k s) := by
  unfold k
  fun_prop

theorem integrableOn_rpow_div {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    IntegrableOn (fun u : ℝ => u ^ (σ - 1) / (1 + u)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := σ - 1) (by linarith))
    refine hi.mono' ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable (fun x hx => ((Real.continuousAt_rpow_const x (σ - 1)
        (Or.inl (ne_of_gt hx.1))).div (by fun_prop) (by linarith [hx.1])).continuousWithinAt) measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      have hx0 := hx.1
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self (by positivity) (by linarith)
  · have hi := integrableOn_Ioi_rpow_of_lt (a := σ - 2) (c := 1) (by linarith) one_pos
    refine hi.mono' ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable (fun x hx => ((Real.continuousAt_rpow_const x (σ - 1)
        (Or.inl (by linarith [mem_Ioi.mp hx]))).div (by fun_prop) (by linarith [mem_Ioi.mp hx])).continuousWithinAt)
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : 1 < x) => ?_)
      have hx0 : 0 < x := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      rw [show σ - 2 = (σ - 1) - 1 by ring, Real.rpow_sub_one hx0.ne' (σ - 1)]
      exact div_le_div_of_nonneg_left (by positivity) hx0 (by linarith)

theorem integrable_k {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    Integrable (k s) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff (measurable_k s).aestronglyMeasurable]
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u (hu : 0 < u) => ?_)
    have he := (exp_neg_integrableOn_Ioi 0 (b := 1 + u) (by linarith)).const_mul (u ^ (s.re - 1))
    refine Integrable.mono' he ((measurable_k s).comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_k s hu, neg_mul]
  · refine (integrableOn_rpow_div h0 h1).congr_fun (fun u (hu : 0 < u) => ?_) measurableSet_Ioi
    simp only
    simp_rw [norm_k s hu]
    rw [integral_const_mul, integral_exp_neg_mul (by linarith)]
    ring

/-- **Mellin de `1/(1+u)`**: `∫₀^∞ u^{s−1}/(1+u) du = Γ(s)·Γ(1−s)`, `0 < Re s < 1`. -/
theorem mellin_inv_one_add {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) / (1 + u) = Gamma s * Gamma (1 - s) := by
  have hswap := integral_integral_swap (f := fun u t => k s (u, t)) (integrable_k h0 h1)
  have hin : ∀ u : ℝ, 0 < u → ∫ t in Ioi (0 : ℝ), k s (u, t) = (u : ℂ) ^ (s - 1) / (1 + u) := by
    intro u hu
    simp only [k]
    rw [integral_const_mul, integral_cexp_neg_mul (by linarith), div_eq_mul_inv]
    push_cast; ring
  have hout : ∀ t : ℝ, 0 < t → ∫ u in Ioi (0 : ℝ), k s (u, t) =
      ((Real.exp (-t) : ℝ) : ℂ) * ((1 / t : ℝ) : ℂ) ^ s * Gamma s := by
    intro t ht
    have := integral_cpow_mul_exp_neg_mul_Ioi h0 (r := t) ht
    calc ∫ u in Ioi (0 : ℝ), k s (u, t)
        = ∫ u in Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * ((u : ℂ) ^ (s - 1) * cexp (-((t : ℂ) * u))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
          simp only [k]
          rw [show (((1 + u) * t : ℝ) : ℂ) = (t : ℂ) + (t * u : ℂ) by push_cast; ring, neg_add, Complex.exp_add,
            Complex.ofReal_exp, Complex.ofReal_neg]
          ring
      _ = ((Real.exp (-t) : ℝ) : ℂ) * ((1 / t : ℝ) : ℂ) ^ s * Gamma s := by
          rw [integral_const_mul, this]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => (hin u hu).symm), hswap,
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => hout t ht)]
  have hG := Complex.Gamma_eq_integral (s := 1 - s) (by simp; linarith)
  rw [hG, Complex.GammaIntegral, integral_mul_const, mul_comm]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have harg : ((t : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ht.le]; exact Real.pi_pos.ne
  rw [show ((1 / t : ℝ) : ℂ) = (t : ℂ)⁻¹ by push_cast; ring, Complex.inv_cpow _ _ harg,
    show (1 - s - 1 : ℂ) = -s by ring, Complex.cpow_neg]

/-- Forma com o seno: `∫₀^∞ u^{s−1}/(1+u) du = π/sin(πs)`. -/
theorem mellin_inv_one_add_sin {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) / (1 + u) = Real.pi / Complex.sin (Real.pi * s) := by
  rw [mellin_inv_one_add h0 h1, Complex.Gamma_mul_Gamma_one_sub]


/-- `(x²)^{w/2−1}·x = x^{w−1}` para `x > 0`. -/
theorem quad_cpow {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x ^ (2 : ℝ) : ℝ) : ℂ) ^ (w / 2 - 1) * (x : ℂ) = (x : ℂ) ^ (w - 1) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.ofReal_cpow hx.le, ← Complex.cpow_mul]
  · rw [show ((2 : ℝ) : ℂ) * (w / 2 - 1) = (w - 1) - 1 by push_cast; ring, Complex.cpow_sub _ _ hx',
      Complex.cpow_one]
    field_simp
  · rw [← Complex.ofReal_log hx.le]; simp; linarith [Real.pi_pos]
  · rw [← Complex.ofReal_log hx.le]; simp; linarith [Real.pi_pos]

/-- `∫₀^∞ u^{w−1}/(1+u²) du = ½·Γ(w/2)Γ(1−w/2)`, `0 < Re w < 2`. -/
theorem mellin_inv_one_add_sq {w : ℂ} (h0 : 0 < w.re) (h2 : w.re < 2) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (w - 1) / (1 + (u : ℂ) ^ 2) = (1 / 2) * (Gamma (w / 2) * Gamma (1 - w / 2)) := by
  have hm := mellin_inv_one_add (s := w / 2) (by simp; linarith) (by simp; linarith)
  have hc := integral_comp_rpow_Ioi (fun y : ℝ => (y : ℂ) ^ (w / 2 - 1) / (1 + y)) (p := 2) two_ne_zero
  rw [hm] at hc
  rw [← hc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  simp only [abs_two, Real.rpow_two, real_smul]
  have hq := quad_cpow hu w
  rw [Real.rpow_two] at hq
  rw [show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
  have h1 : (1 + ((u ^ 2 : ℝ) : ℂ)) = 1 + (u : ℂ) ^ 2 := by push_cast; ring
  rw [h1]
  have hne : (1 + (u : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < 1 + u ^ 2 := by positivity
    exact_mod_cast this.ne'
  rw [← hq]; push_cast; field_simp

/-- `A_β(w) = ∫₀^∞ x^{w−1}/(x² + β²) dx = ½·β^{w−2}·Γ(w/2)Γ(1−w/2)`, `β > 0`, `0 < Re w < 2`. -/
theorem mellin_quad {β : ℝ} (hβ : 0 < β) {w : ℂ} (h0 : 0 < w.re) (h2 : w.re < 2) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (w - 1) / ((x : ℂ) ^ 2 + (β : ℂ) ^ 2) =
      (β : ℂ) ^ (w - 2) * ((1 / 2) * (Gamma (w / 2) * Gamma (1 - w / 2))) := by
  have hc := integral_comp_mul_left_Ioi (fun x : ℝ => (x : ℂ) ^ (w - 1) / ((x : ℂ) ^ 2 + (β : ℂ) ^ 2)) 0 hβ
  rw [mul_zero] at hc
  have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hl : ∫ u in Ioi (0 : ℝ), (((β * u : ℝ) : ℂ) ^ (w - 1) / (((β * u : ℝ) : ℂ) ^ 2 + (β : ℂ) ^ 2)) =
      (β : ℂ) ^ (w - 3) * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (w - 1) / (1 + (u : ℂ) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    show _ = _
    push_cast
    rw [Complex.mul_cpow_ofReal_nonneg hβ.le hu.le]
    have hne : (1 + (u : ℂ) ^ 2) ≠ 0 := by
      have : (0 : ℝ) < 1 + u ^ 2 := by positivity
      exact_mod_cast this.ne'
    have e : (β : ℂ) ^ (w - 1) = (β : ℂ) ^ (w - 3) * (β : ℂ) ^ 2 := by
      rw [show w - 1 = (w - 3) + 2 by ring, Complex.cpow_add _ _ hβc]; norm_cast
    rw [e]
    have hinv : (1 + (u : ℂ) ^ 2) * (1 + (u : ℂ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hne
    field_simp
    linear_combination ((β : ℂ) ^ (w - 3) * (u : ℂ) ^ (w - 1)) * hinv
  rw [hl, mellin_inv_one_add_sq h0 h2, real_smul] at hc
  have e2 : (β : ℂ) ^ (w - 2) = (β : ℂ) * (β : ℂ) ^ (w - 3) := by
    rw [show w - 2 = (w - 3) + 1 by ring, Complex.cpow_add _ _ hβc, Complex.cpow_one]; ring
  rw [e2]
  have hb : ((β⁻¹ : ℝ) : ℂ) = (β : ℂ)⁻¹ := by push_cast; rfl
  rw [hb] at hc
  field_simp at hc ⊢
  linear_combination (-1) * hc

end ATK.RHMellin
