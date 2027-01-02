import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction

-- Serve a: bsd (B6 via E27, lado eta). Expansão de η(3z)²η(9z)² pelo teorema pentagonal e Mellin → Dirichlet.

/-! # E27: o lado eta

`theta a x = η(i a x)² η(i x/a)²` e `etaL27` são as mesmas definições da rodada 566
(`NativeFermatEta566`, `NativeFermatEtaMellin566`), reescritas aqui sem a cadeia da rodada 566.
* `eta_axis_euler`: `η(iy) = e^{−2πy/24}·φ(e^{−2πy})`, `φ` a função de Euler (Mathlib).
* `theta_eq_Q`: `θ(√3,x) = Q·φ(Q³)²·φ(Q⁹)²`, `Q = e^{−2πx/√27}`.
-/

namespace ATK.BSDE27Eta
open Complex Real Set Filter Topology MeasureTheory

noncomputable section

def axis (t : ℝ) : ℂ := (t : ℂ) * I

def theta (a x : ℝ) : ℂ := ModularForm.eta (axis (a * x)) ^ 2 * ModularForm.eta (axis (x / a)) ^ 2

def etaL27 (s : ℂ) : ℂ :=
  ((2 * Real.pi / Real.sqrt 27 : ℝ) : ℂ) ^ s * mellin (theta (Real.sqrt 3)) s * (1 / Gamma s)

/-- `q = e^{2πi·iy} = e^{−2πy}`. -/
theorem qaxis (y : ℝ) : cexp (2 * Real.pi * I * axis y) = ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp, axis]; congr 1; push_cast
  linear_combination (2 * Real.pi * (y:ℂ)) * Complex.I_sq

theorem norm_qaxis {y : ℝ} (hy : 0 < y) : ‖((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

theorem eta_axis_euler {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (axis y) = ((Real.exp (-2 * Real.pi * y / 24) : ℝ) : ℂ) *
      eulerFunction ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) := by
  unfold ModularForm.eta
  congr 1
  · simp only [Function.Periodic.qParam]
    rw [Complex.ofReal_exp]; congr 1; unfold axis; push_cast
    linear_combination (2 * Real.pi * (y:ℂ) / 24) * Complex.I_sq
  · rw [eulerFunction_eq_tprod (norm_qaxis hy)]
    congr 1; ext n
    rw [ModularForm.eta_q_eq_pow, qaxis]

/-- `θ(√3,x) = Q·φ(Q³)²·φ(Q⁹)²`, `Q = e^{−2πx/√27}`. -/
theorem theta_eq_Q {x : ℝ} (hx : 0 < x) :
    theta (Real.sqrt 3) x = ((Real.exp (-2 * Real.pi * x / Real.sqrt 27) : ℝ) : ℂ) *
      eulerFunction (((Real.exp (-2 * Real.pi * x / Real.sqrt 27) : ℝ) : ℂ) ^ 9) ^ 2 *
      eulerFunction (((Real.exp (-2 * Real.pi * x / Real.sqrt 27) : ℝ) : ℂ) ^ 3) ^ 2 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  unfold theta
  rw [eta_axis_euler (mul_pos h3 hx), eta_axis_euler (div_pos hx h3)]
  set Q := Real.exp (-2 * Real.pi * x / Real.sqrt 27)
  have hQ9 : Real.exp (-2 * Real.pi * (Real.sqrt 3 * x)) = Q ^ 9 := by
    rw [← Real.exp_nat_mul]; congr 1; rw [h27]; field_simp; push_cast; nlinarith [hs3]
  have hQ3 : Real.exp (-2 * Real.pi * (x / Real.sqrt 3)) = Q ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; rw [h27]; field_simp; push_cast; ring
  have hpre : Real.exp (-2 * Real.pi * (Real.sqrt 3 * x) / 24) ^ 2 *
      Real.exp (-2 * Real.pi * (x / Real.sqrt 3) / 24) ^ 2 = Q := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; rw [h27]
    field_simp; push_cast; nlinarith [hs3]
  rw [hQ9, hQ3]; push_cast
  rw [← hpre]; push_cast; ring


/-! ## Expansão em ℤ⁴ pelo teorema pentagonal -/

abbrev K4 := (ℤ × ℤ) × (ℤ × ℤ)

/-- Expoente: `N(k) = 1 + 3p(a) + 3p(b) + 9p(c) + 9p(d)`. -/
def Nk (k : K4) : ℕ := 1 + 3 * pentagonal k.1.1 + 3 * pentagonal k.1.2 + 9 * pentagonal k.2.1 + 9 * pentagonal k.2.2

def sgu (k : ℤ) : ℂ := (((k.negOnePow : ℤˣ) : ℤ) : ℂ)

def sg (k : K4) : ℂ := sgu k.1.1 * sgu k.1.2 * (sgu k.2.1 * sgu k.2.2)

theorem norm_sgu (k : ℤ) : ‖sgu k‖ = 1 := by
  unfold sgu; rcases Int.units_eq_one_or k.negOnePow with h | h <;> rw [h] <;> simp

theorem norm_sg (k : K4) : ‖sg k‖ = 1 := by simp [sg, norm_sgu]

def pf (w : ℂ) (k : ℤ) : ℂ := sgu k * w ^ pentagonal k

theorem hasSum_pf {w : ℂ} (hw : ‖w‖ < 1) : HasSum (pf w) (eulerFunction w) := by
  have := hasSum_eulerFunction_pentagonal (R := ℂ) hw
  unfold pf sgu; exact this

theorem summable_norm_pf {w : ℂ} (hw : ‖w‖ < 1) : Summable fun k => ‖pf w k‖ := by
  have h := (summable_geometric_of_lt_one (norm_nonneg w) hw).comp_injective pentagonal_injective
  refine h.congr fun k => ?_
  simp [pf, norm_sgu, norm_pow]

theorem Nk_pos (k : K4) : 1 ≤ Nk k := by unfold Nk; omega

theorem term_eq (Q : ℂ) (k : K4) :
    Q * (pf (Q ^ 3) k.1.1 * pf (Q ^ 3) k.1.2 * (pf (Q ^ 9) k.2.1 * pf (Q ^ 9) k.2.2)) = sg k * Q ^ Nk k := by
  unfold pf sg Nk
  generalize pentagonal k.1.1 = A
  generalize pentagonal k.1.2 = B
  generalize pentagonal k.2.1 = C
  generalize pentagonal k.2.2 = D
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  ring

/-- **θ(√3,x) = Σ_{k∈ℤ⁴} sg(k)·Q^{N(k)}**. -/
theorem theta_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : K4 => sg k * (((Real.exp (-2 * Real.pi * x / Real.sqrt 27) : ℝ) : ℂ) ^ Nk k))
      (theta (Real.sqrt 3) x) := by
  have hQ : ‖((Real.exp (-2 * Real.pi * x / Real.sqrt 27) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    have : 0 < 2 * Real.pi * x / Real.sqrt 27 := by positivity
    have e : -2 * Real.pi * x / Real.sqrt 27 = -(2 * Real.pi * x / Real.sqrt 27) := by ring
    linarith
  rw [theta_eq_Q hx]
  generalize ((Real.exp (-2 * Real.pi * x / Real.sqrt 27) : ℝ) : ℂ) = Q at hQ ⊢
  have hQn : ∀ n : ℕ, 0 < n → ‖Q ^ n‖ < 1 := fun n hn => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ hn.ne'
  have h3 := hasSum_pf (hQn 3 (by norm_num)); have h9 := hasSum_pf (hQn 9 (by norm_num))
  have s3 := summable_norm_pf (hQn 3 (by norm_num)); have s9 := summable_norm_pf (hQn 9 (by norm_num))
  have hA := h3.mul h3 (summable_mul_of_summable_norm s3 s3)
  have hB := h9.mul h9 (summable_mul_of_summable_norm s9 s9)
  have sA : Summable (fun p : ℤ × ℤ => ‖pf (Q ^ 3) p.1 * pf (Q ^ 3) p.2‖) := s3.mul_norm s3
  have sB : Summable (fun p : ℤ × ℤ => ‖pf (Q ^ 9) p.1 * pf (Q ^ 9) p.2‖) := s9.mul_norm s9
  have hC := hA.mul hB (summable_mul_of_summable_norm (f := fun p : ℤ × ℤ => pf (Q ^ 3) p.1 * pf (Q ^ 3) p.2)
    (g := fun p : ℤ × ℤ => pf (Q ^ 9) p.1 * pf (Q ^ 9) p.2) sA sB)
  have hD := hC.mul_left Q
  have e : (fun k : K4 => sg k * Q ^ Nk k) =
      fun k => Q * (pf (Q ^ 3) k.1.1 * pf (Q ^ 3) k.1.2 * (pf (Q ^ 9) k.2.1 * pf (Q ^ 9) k.2.2)) :=
    funext fun k => (term_eq Q k).symm
  rw [e]
  generalize eulerFunction (Q ^ 3) = E3 at hD ⊢
  generalize eulerFunction (Q ^ 9) = E9 at hD ⊢
  rw [show Q * E9 ^ 2 * E3 ^ 2 = Q * (E3 * E3 * (E9 * E9)) by ring]
  exact hD


/-! ## Somabilidade de `Σ_k N(k)^{−σ}` para `σ > 2` -/

theorem pent_ge_sq (k : ℤ) : (k : ℝ) ^ 2 ≤ (pentagonal k : ℝ) := by
  have h := two_mul_natCast_pentagonal k
  have h' : (2 : ℝ) * (pentagonal k : ℝ) = (k : ℝ) * (3 * k - 1) := by exact_mod_cast h
  have : (k : ℝ) ^ 2 ≤ (k : ℝ) * (3 * k - 1) / 2 := by
    have hk : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rcases le_or_gt k 0 with h0 | h0
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast h0
        nlinarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
        nlinarith
    nlinarith
  linarith

def hh (σ : ℝ) (k : ℤ) : ℝ := (1 + (pentagonal k : ℝ)) ^ (-(σ / 4))

theorem hh_nonneg (σ : ℝ) (k : ℤ) : 0 ≤ hh σ k := Real.rpow_nonneg (by positivity) _

theorem summable_hh {σ : ℝ} (hσ : 2 < σ) : Summable (hh σ) := by
  refine Summable.of_norm_bounded_eventually (summable_abs_int_rpow (b := σ / 2) (by linarith)) ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg σ k), hh]
  have hk' : 0 < |(k : ℝ)| := by simpa using hk
  have h1 : |(k : ℝ)| ^ 2 ≤ 1 + (pentagonal k : ℝ) := by
    rw [sq_abs]; linarith [pent_ge_sq k]
  calc (1 + (pentagonal k : ℝ)) ^ (-(σ / 4)) ≤ (|(k : ℝ)| ^ 2) ^ (-(σ / 4)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = |(k : ℝ)| ^ (-(σ / 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring

theorem Nk_rpow_le {σ : ℝ} (hσ : 0 ≤ σ) (k : K4) :
    ((Nk k : ℕ) : ℝ) ^ (-σ) ≤ hh σ k.1.1 * hh σ k.1.2 * (hh σ k.2.1 * hh σ k.2.2) := by
  have hN : (0 : ℝ) < Nk k := by exact_mod_cast Nk_pos k
  have hge : ∀ i : ℤ, i = k.1.1 ∨ i = k.1.2 ∨ i = k.2.1 ∨ i = k.2.2 →
      (Nk k : ℝ) ^ (-(σ / 4)) ≤ hh σ i := by
    intro i hi
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have : (1 + pentagonal i : ℕ) ≤ Nk k := by unfold Nk; rcases hi with rfl | rfl | rfl | rfl <;> omega
    exact_mod_cast this
  have e : ((Nk k : ℕ) : ℝ) ^ (-σ) = ((Nk k : ℝ) ^ (-(σ / 4))) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; congr 1; push_cast; ring
  rw [e]
  have h0 : 0 ≤ (Nk k : ℝ) ^ (-(σ / 4)) := Real.rpow_nonneg hN.le _
  calc ((Nk k : ℝ) ^ (-(σ / 4))) ^ 4 = (Nk k : ℝ) ^ (-(σ / 4)) * (Nk k : ℝ) ^ (-(σ / 4)) *
        ((Nk k : ℝ) ^ (-(σ / 4)) * (Nk k : ℝ) ^ (-(σ / 4))) := by ring
    _ ≤ _ := by
      have h1 := hge k.1.1 (Or.inl rfl)
      have h2 := hge k.1.2 (Or.inr (Or.inl rfl))
      have h3 := hge k.2.1 (Or.inr (Or.inr (Or.inl rfl)))
      have h4 := hge k.2.2 (Or.inr (Or.inr (Or.inr rfl)))
      exact mul_le_mul (mul_le_mul h1 h2 h0 (hh_nonneg _ _)) (mul_le_mul h3 h4 h0 (hh_nonneg _ _))
        (mul_nonneg h0 h0) (mul_nonneg (hh_nonneg _ _) (hh_nonneg _ _))

theorem summable_Nk {σ : ℝ} (hσ : 2 < σ) : Summable fun k : K4 => ((Nk k : ℕ) : ℝ) ^ (-σ) := by
  have h1 := summable_hh hσ
  have h2 : Summable fun p : ℤ × ℤ => hh σ p.1 * hh σ p.2 :=
    h1.mul_of_nonneg h1 (hh_nonneg σ) (hh_nonneg σ)
  have h3 : Summable fun k : K4 => (hh σ k.1.1 * hh σ k.1.2) * (hh σ k.2.1 * hh σ k.2.2) :=
    h2.mul_of_nonneg h2 (fun p => mul_nonneg (hh_nonneg σ _) (hh_nonneg σ _))
      (fun p => mul_nonneg (hh_nonneg σ _) (hh_nonneg σ _))
  exact h3.of_nonneg_of_le (fun k => Real.rpow_nonneg (by positivity) _) (Nk_rpow_le (by linarith))


/-! ## Mellin termo a termo -/

def rk (k : K4) : ℝ := 2 * Real.pi * (Nk k : ℝ) / Real.sqrt 27

theorem rk_pos (k : K4) : 0 < rk k := by
  have : (0 : ℝ) < Nk k := by exact_mod_cast Nk_pos k
  unfold rk; positivity

theorem Qpow (t : ℝ) (k : K4) :
    ((Real.exp (-2 * Real.pi * t / Real.sqrt 27) : ℝ) : ℂ) ^ Nk k = cexp (-((rk k : ℂ) * t)) := by
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, Complex.ofReal_exp]; congr 1; unfold rk; push_cast; ring

def Fk (s : ℂ) (k : K4) (t : ℝ) : ℂ := (t : ℂ) ^ (s - 1) * (sg k * cexp (-((rk k : ℂ) * t)))

theorem norm_Fk (s : ℂ) (k : K4) {t : ℝ} (ht : 0 < t) :
    ‖Fk s k t‖ = t ^ (s.re - 1) * Real.exp (-(rk k * t)) := by
  unfold Fk
  rw [norm_mul, norm_mul, norm_sg, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  simp

theorem integrable_Fk {s : ℂ} (hs : 0 < s.re) (k : K4) : IntegrableOn (Fk s k) (Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * Real.exp (-(rk k * t))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re - 1) (b := rk k)
      (by linarith) one_pos (rk_pos k)
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
  refine Integrable.mono' hg ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ContinuousAt.continuousWithinAt ?_) measurableSet_Ioi
    unfold Fk
    exact (Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht))).mul (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_Fk s k ht]

theorem integral_Fk {s : ℂ} (hs : 0 < s.re) (k : K4) :
    ∫ t in Ioi 0, Fk s k t = sg k * ((1 / (rk k : ℂ)) ^ s * Gamma s) := by
  unfold Fk
  simp_rw [mul_left_comm _ (sg k)]
  rw [MeasureTheory.integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (rk_pos k)]

theorem integral_norm_Fk {s : ℂ} (hs : 0 < s.re) (k : K4) :
    ∫ t in Ioi 0, ‖Fk s k t‖ = (1 / rk k) ^ s.re * Real.Gamma s.re := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => norm_Fk s k ht)]
  exact Real.integral_rpow_mul_exp_neg_mul_Ioi hs (rk_pos k)

theorem summable_integral_norm {s : ℂ} (hs : 2 < s.re) :
    Summable fun k => ∫ t in Ioi 0, ‖Fk s k t‖ := by
  simp_rw [integral_norm_Fk (show 0 < s.re by linarith)]
  refine ((summable_Nk hs).mul_left ((Real.sqrt 27 / (2 * Real.pi)) ^ s.re * Real.Gamma s.re)).congr
    fun k => ?_
  have hN : (0 : ℝ) < Nk k := by exact_mod_cast Nk_pos k
  have e : 1 / rk k = (Real.sqrt 27 / (2 * Real.pi)) * (Nk k : ℝ)⁻¹ := by
    unfold rk; field_simp
  rw [e, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hN.le, Real.rpow_neg hN.le]
  ring

theorem mellin_theta {s : ℂ} (hs : 2 < s.re) :
    mellin (theta (Real.sqrt 3)) s = ∑' k, sg k * ((1 / (rk k : ℂ)) ^ s * Gamma s) := by
  unfold mellin
  have h1 : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • theta (Real.sqrt 3) t = ∑' k, Fk s k t := by
    intro t ht
    rw [← (theta_hasSum ht).tsum_eq, smul_eq_mul, ← tsum_mul_left]
    congr 1; ext k; unfold Fk; rw [Qpow]
  rw [setIntegral_congr_fun measurableSet_Ioi h1,
    ← integral_tsum_of_summable_integral_norm (fun k => integrable_Fk (by linarith) k) (summable_integral_norm hs)]
  congr 1; ext k; exact integral_Fk (by linarith) k

theorem arg_natCast_ne (n : ℕ) : ((n : ℂ)).arg ≠ Real.pi := by
  rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.arg_ofReal_of_nonneg (by positivity)]
  exact Real.pi_pos.ne

/-- **etaL27(s) = Σ_{k∈ℤ⁴} sg(k)·N(k)^{−s}**, `Re s > 2`. -/
theorem etaL27_dirichlet {s : ℂ} (hs : 2 < s.re) : etaL27 s = ∑' k, sg k * ((Nk k : ℂ) ^ s)⁻¹ := by
  unfold etaL27; rw [mellin_theta hs]
  have hΓ : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have key : ∀ k : K4, ((2 * Real.pi / Real.sqrt 27 : ℝ) : ℂ) ^ s * (1 / (rk k : ℂ)) ^ s = ((Nk k : ℂ) ^ s)⁻¹ := by
    intro k
    have hN : (0 : ℝ) < Nk k := by exact_mod_cast Nk_pos k
    rw [show (1 / (rk k : ℂ)) = ((1 / rk k : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by have := rk_pos k; positivity)]
    have e : 2 * Real.pi / Real.sqrt 27 * (1 / rk k) = (Nk k : ℝ)⁻¹ := by
      unfold rk; field_simp
    rw [← Complex.ofReal_mul, e, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.inv_cpow _ _ (arg_natCast_ne _)]
  rw [← tsum_mul_left, ← tsum_mul_right]
  congr 1; ext k
  rw [← key k]; field_simp

theorem summable_dirichlet {s : ℂ} (hs : 2 < s.re) : Summable fun k : K4 => sg k * ((Nk k : ℂ) ^ s)⁻¹ := by
  refine (summable_Nk hs).of_norm_bounded (fun k => le_of_eq ?_)
  have hN : (0 : ℝ) < Nk k := by exact_mod_cast Nk_pos k
  rw [norm_mul, norm_sg, one_mul, norm_inv, show ((Nk k : ℂ)) = ((Nk k : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hN, Real.rpow_neg hN.le]

/-- Coeficientes de η(3z)²η(9z)²: `b(n) = Σ_{N(k)=n} sg(k)`. -/
def bC (n : ℕ) : ℂ := ∑' k : Nk ⁻¹' {n}, sg k

/-- **Lado eta como série L**: `etaL27(s) = Σ b(n) n^{−s}` para `Re s > 2`. -/
theorem etaL27_LSeries {s : ℂ} (hs : 2 < s.re) : etaL27 s = LSeries bC s := by
  have h := (summable_dirichlet hs).hasSum.tsum_fiberwise Nk
  rw [etaL27_dirichlet hs, ← h.tsum_eq]
  unfold LSeries; congr 1; ext n
  rcases eq_or_ne n 0 with rfl | hn
  · haveI : IsEmpty (Nk ⁻¹' {0}) := ⟨fun ⟨k, hk⟩ => by
      simp only [mem_preimage, mem_singleton_iff] at hk; have := Nk_pos k; omega⟩
    rw [tsum_empty, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, bC, div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [show Nk k = n from k.2]

theorem bC_mod {n : ℕ} (hn : n % 3 ≠ 1) : bC n = 0 := by
  unfold bC
  haveI : IsEmpty (Nk ⁻¹' {n}) := ⟨fun ⟨k, hk⟩ => by
    simp only [mem_preimage, mem_singleton_iff] at hk; apply hn; rw [← hk]; unfold Nk; omega⟩
  exact tsum_empty

/-! ## Redução da ponte B6 (E27) à identidade de coeficientes -/

/-- A curva E27: `y² + y = x³ − 7`. -/
def E27 : WeierstrassCurve ℚ := ⟨0, 0, 1, 0, -7⟩

/-- Se os coeficientes de η(3z)²η(9z)² coincidem com os de Dirichlet de `L(E27)`, então
`etaL27 = L(E27,·)` em `Re s > 2`. -/
theorem hEuler_de_coef (h : ∀ n, bC n = ((E27.LFunction n : ℤ) : ℂ)) {s : ℂ} (hs : 2 < s.re) :
    etaL27 s = E27.LSeries s := by
  rw [etaL27_LSeries hs]
  unfold WeierstrassCurve.LSeries
  congr 1; ext n; simp [h n]

end

end ATK.BSDE27Eta
