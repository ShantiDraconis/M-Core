import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

-- Serve a: rh (cota de Gabcke, tijolo 3a). Γ(s)ζ(s) = ∫₀^∞ x^{s−1}/(eˣ − 1) dx para Re s > 1.

/-! # Representação integral de Riemann, primeira parte

`Γ(s) ζ(s) = ∫₀^∞ x^{s−1}/(eˣ − 1) dx` (Re s > 1). É o ponto de partida de Riemann para a integral de contorno que
dá a fórmula de Riemann–Siegel. A Mathlib do pino não tem esta identidade.
-/

namespace ATK.RHIntegralBose
open Complex MeasureTheory Set Filter

theorem termo {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * cexp (-(((n + 1 : ℕ) : ℝ) * x)) =
      (1 / ((n + 1 : ℕ) : ℝ) : ℂ) ^ s * Gamma s := by
  have := integral_cpow_mul_exp_neg_mul_Ioi hs (r := ((n + 1 : ℕ) : ℝ)) (by positivity)
  simpa using this

theorem serie_geom {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasSum (fun n : ℕ => (x : ℂ) ^ (s - 1) * cexp (-(((n + 1 : ℕ) : ℝ) * x)))
      ((x : ℂ) ^ (s - 1) / (Real.exp x - 1)) := by
  set q : ℂ := cexp (-(x : ℂ)) with hq
  have hqn : ‖q‖ < 1 := by
    rw [hq, Complex.norm_exp]; simp; exact hx
  have hg := hasSum_geometric_of_norm_lt_one hqn
  have hpow : ∀ n : ℕ, cexp (-(((n + 1 : ℕ) : ℝ) * x)) = q * q ^ n := by
    intro n
    rw [hq, ← pow_succ', ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hval : (x : ℂ) ^ (s - 1) * (q * (1 - q)⁻¹) = (x : ℂ) ^ (s - 1) / (Real.exp x - 1) := by
    have hex : (Real.exp x : ℂ) = cexp x := by push_cast; rfl
    have h1 : (1 : ℂ) - q ≠ 0 := by
      intro h; have : q = 1 := by linear_combination -h
      rw [this] at hqn; simp at hqn
    have h2 : (Real.exp x : ℂ) - 1 ≠ 0 := by
      have : (1 : ℝ) < Real.exp x := by have := Real.add_one_le_exp x; linarith
      exact_mod_cast (sub_ne_zero.mpr this.ne')
    have hqe : q * cexp x = 1 := by rw [hq, ← Complex.exp_add]; simp
    rw [hex] at h2 ⊢
    rw [div_eq_mul_inv]
    congr 1
    field_simp
    linear_combination hqe
  simp_rw [hpow]
  rw [← hval]
  exact (hg.mul_left q).mul_left _


/-- Norma do termo `n`. -/
theorem norma_termo {s : ℂ} (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (s - 1) * cexp (-(((n + 1 : ℕ) : ℝ) * x))‖ =
      x ^ (s.re - 1) * Real.exp (-(((n + 1 : ℕ) : ℝ) * x)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp]
  congr 2
  rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]

theorem integravel_termo {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-(((n + 1 : ℕ) : ℝ) * x))) (Ioi 0) := by
  have hr : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hg := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re - 1) (by linarith) one_pos hr
  simp only [Real.rpow_one] at hg
  refine Integrable.mono' hg ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul ?_ (by fun_prop)
    exact (continuousAt_ofReal_cpow_const x (s - 1) (Or.inr (ne_of_gt hx))).comp continuousAt_id
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    rw [norma_termo n hx, neg_mul]

theorem integral_norma_termo {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * cexp (-(((n + 1 : ℕ) : ℝ) * x))‖ =
      (1 / ((n + 1 : ℕ) : ℝ)) ^ s.re * Real.Gamma s.re := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => norma_termo (s := s) n hx)]
  exact Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity)

/-- **Representação de Riemann**: `Γ(s) ζ(s) = ∫₀^∞ x^{s−1}/(eˣ − 1) dx` para `Re s > 1`. -/
theorem gamma_mul_zeta {s : ℂ} (hs : 1 < s.re) :
    Gamma s * riemannZeta s = ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) / (Real.exp x - 1) := by
  have hs0 : 0 < s.re := by linarith
  have hsum : Summable fun n : ℕ =>
      ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (s - 1) * cexp (-(((n + 1 : ℕ) : ℝ) * x))‖ := by
    simp_rw [integral_norma_termo hs0]
    refine Summable.mul_right _ ?_
    have := (Real.summable_one_div_nat_add_rpow 1 s.re).mpr hs
    refine this.congr fun n => ?_
    have h1 : (0 : ℝ) ≤ n + 1 := by positivity
    rw [abs_of_nonneg h1]; push_cast
    rw [Real.div_rpow zero_le_one h1, Real.one_rpow]
  have key := integral_tsum_of_summable_integral_norm (integravel_termo hs0) hsum
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => (serie_geom hx s).tsum_eq)] at key
  rw [← key, zeta_eq_tsum_one_div_nat_add_one_cpow hs, ← tsum_mul_left]
  congr 1; funext n
  rw [termo hs0 n, mul_comm]
  congr 1
  have harg : ((n + 1 : ℂ)).arg ≠ Real.pi := by
    rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  push_cast
  rw [one_div, one_div, inv_cpow _ _ harg]

end ATK.RHIntegralBose
