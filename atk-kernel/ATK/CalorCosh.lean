import ATK.DBNFechado
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# ATK — `cos(aD)^n H₀` pelo lado de Fourier e o limite `cos(√(2t/n)D)^n H₀ → H_t`

* `G n a z = ∫₀^∞ Φ(u) cosh(au)ⁿ cos(zu) du`; `G 0 a = H₀` (`G_zero`) e
  **`G (n+1) a z = (G n a (z + ia) + G n a (z − ia))/2`** (`G_succ`): o passo `cos(aD)` multiplica o núcleo por
  `cosh(au)`.
* **`tendstoUniformlyOn_G`**: com `aₙ = √(2t/n)`, `G n aₙ → H_t` uniformemente em discos (`t ≥ 0`), por convergência
  dominada: `(1 + tu²/n)ⁿ ≤ cosh(aₙu)ⁿ ≤ e^{tu²}`.

Junto com o lema da faixa (`ATK.FaixaDeBruijn`) é o caminho de de Bruijn para `H_t` sem representação gaussiana.
-/

open Complex Filter Topology Metric Set MeasureTheory

namespace ATK.CalorCosh

open ATK.DBN ATK.DBNF ATK.XiCresc
open ATK.XiPhi (Phi)

noncomputable def pesoC (n : ℕ) (a u : ℝ) : ℝ := Phi u * Real.cosh (a * u) ^ n

noncomputable def G (n : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (pesoC n a u : ℂ) * Complex.cos (z * u)

theorem cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem one_add_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := Real.hasSum_cosh x
  have h2 := sum_le_hasSum (Finset.range 2) (fun i _ => by
    have : 0 ≤ x ^ (2 * i) := by rw [pow_mul]; positivity
    positivity) h
  simpa [Finset.sum_range_succ] using h2

theorem pesoC_cota {n : ℕ} {a y u : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    |pesoC n a u| * Real.exp (y * u) ≤
      160 * Real.exp (|(0 : ℝ)| + (n * a + y) + (|(0 : ℝ)| + (n * a + y)) ^ 2) * Real.exp (-u) := by
  have h := peso_cota (t := 0) (y := n * a + y) (by positivity) hu
  have hp : |peso 0 u| = |Phi u| := by simp [peso]
  rw [hp] at h
  have hc : Real.cosh (a * u) ^ n ≤ Real.exp (n * a * u) := by
    calc Real.cosh (a * u) ^ n ≤ Real.exp (a * u) ^ n :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_of_nonneg (by positivity)) n
      _ = Real.exp (n * a * u) := by rw [← Real.exp_nat_mul]; ring_nf
  calc |pesoC n a u| * Real.exp (y * u) = |Phi u| * Real.cosh (a * u) ^ n * Real.exp (y * u) := by
        rw [pesoC, abs_mul, abs_of_pos (pow_pos (Real.cosh_pos _) n)]
    _ ≤ |Phi u| * Real.exp (n * a * u) * Real.exp (y * u) := by gcongr
    _ = |Phi u| * Real.exp ((n * a + y) * u) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := h

theorem continuousOn_pesoC (n : ℕ) (a : ℝ) : ContinuousOn (pesoC n a) (Ici 0) :=
  continuousOn_Phi.mul ((by fun_prop : Continuous fun u : ℝ => Real.cosh (a * u) ^ n).continuousOn)

theorem integrable_GC (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    Integrable (fun u : ℝ => (pesoC n a u : ℂ) * Complex.cos (z * u)) (volume.restrict (Ioi 0)) := by
  refine Integrable.mono' (ATK.XiPhi.integrableOn_exp_neg_mul
    (160 * Real.exp (|(0 : ℝ)| + (n * a + ‖z‖) + (|(0 : ℝ)| + (n * a + ‖z‖)) ^ 2))) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_pesoC n a).mono Ioi_subset_Ici_self)).mul ?_
    exact (by fun_prop : Continuous fun u : ℝ => Complex.cos (z * u)).continuousOn
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 ≤ u := le_of_lt hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hc : ‖Complex.cos (z * u)‖ ≤ Real.exp (‖z‖ * u) := by
      refine (norm_cos_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
    calc |pesoC n a u| * ‖Complex.cos (z * u)‖ ≤ |pesoC n a u| * Real.exp (‖z‖ * u) :=
          mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ ≤ _ := pesoC_cota ha (norm_nonneg z) hu0

theorem G_zero (a : ℝ) (z : ℂ) : G 0 a z = H 0 z := by
  unfold G H
  congr 1
  funext u
  simp [pesoC, peso]

theorem cos_media (z : ℂ) (a u : ℝ) :
    Complex.cos ((z + a * I) * u) + Complex.cos ((z - a * I) * u) =
      2 * ((Real.cosh (a * u) : ℝ) : ℂ) * Complex.cos (z * u) := by
  have e1 : (z + a * I) * u = z * u + ((a * u : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : (z - a * I) * u = z * u - ((a * u : ℝ) : ℂ) * I := by push_cast; ring
  rw [e1, e2, Complex.cos_add, Complex.cos_sub, Complex.cos_mul_I, Complex.ofReal_cosh]
  ring

/-- **O passo `cos(aD)`**: `G (n+1) a z = (G n a (z + ia) + G n a (z − ia))/2`. -/
theorem G_succ (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    G (n + 1) a z = (G n a (z + a * I) + G n a (z - a * I)) / 2 := by
  unfold G
  rw [← integral_add (integrable_GC n ha _) (integrable_GC n ha _), ← integral_div]
  congr 1
  funext u
  rw [← mul_add, cos_media]
  simp only [pesoC, pow_succ]
  push_cast
  ring

/-! ## O limite -/

theorem cosh_pow_le {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) (u : ℝ) :
    Real.cosh (Real.sqrt (2 * t / n) * u) ^ n ≤ Real.exp (t * u ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc Real.cosh (Real.sqrt (2 * t / n) * u) ^ n
      ≤ Real.exp ((Real.sqrt (2 * t / n) * u) ^ 2 / 2) ^ n :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) n
    _ = Real.exp (t * u ^ 2) := by
        rw [← Real.exp_nat_mul, mul_pow, Real.sq_sqrt (by positivity)]
        congr 1; field_simp

theorem tendsto_cosh_pow {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    Tendsto (fun n : ℕ => Real.cosh (Real.sqrt (2 * t / n) * u) ^ n) atTop (𝓝 (Real.exp (t * u ^ 2))) := by
  have hlow := Real.tendsto_one_add_div_pow_exp (t * u ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := one_add_le_cosh (Real.sqrt (2 * t / n) * u)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    have e : 2 * t / n * u ^ 2 / 2 = t * u ^ 2 / n := by field_simp
    rw [e] at h1
    exact pow_le_pow_left₀ (by positivity) h1 n
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact cosh_pow_le ht hn u

theorem tendsto_int_difC {t R : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => ∫ u in Ioi (0 : ℝ),
      |pesoC n (Real.sqrt (2 * t / n)) u - peso t u| * Real.exp (R * u)) atTop (𝓝 0) := by
  set K := 160 * Real.exp (|t| + R + (|t| + R) ^ 2)
  have h := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ))
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n u => |pesoC n (Real.sqrt (2 * t / n)) u - peso t u| * Real.exp (R * u))
    (f := fun _ => (0 : ℝ)) (fun u => 2 * K * Real.exp (-u)) (Eventually.of_forall fun n => ?_) ?_
    (ATK.XiPhi.integrableOn_exp_neg_mul (2 * K)) ?_
  · simpa using h
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((((continuousOn_pesoC n _).sub (continuousOn_peso t)).abs).mono Ioi_subset_Ici_self).mul
      (by fun_prop : Continuous fun u : ℝ => Real.exp (R * u)).continuousOn
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 ≤ u := le_of_lt hu
    have h1 : |pesoC n (Real.sqrt (2 * t / n)) u| ≤ |peso t u| := by
      rw [pesoC, peso, abs_mul, abs_mul, abs_of_pos (pow_pos (Real.cosh_pos _) n),
        abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (cosh_pow_le ht hn u) (abs_nonneg _)
    have h3 := peso_cota (t := t) (y := R) hR hu0
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    have h4 := abs_sub (pesoC n (Real.sqrt (2 * t / n)) u) (peso t u)
    have he := Real.exp_pos (R * u)
    calc |pesoC n (Real.sqrt (2 * t / n)) u - peso t u| * Real.exp (R * u)
        ≤ (|peso t u| + |peso t u|) * Real.exp (R * u) := by gcongr; linarith
      _ = 2 * (|peso t u| * Real.exp (R * u)) := by ring
      _ ≤ 2 * (K * Real.exp (-u)) := by gcongr
      _ = 2 * K * Real.exp (-u) := by ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => ?_
    have h1 := (tendsto_cosh_pow ht u).const_mul (Phi u)
    have h2 : Tendsto (fun n : ℕ => pesoC n (Real.sqrt (2 * t / n)) u - peso t u) atTop (𝓝 0) := by
      have := h1.sub_const (peso t u)
      rw [show Phi u * Real.exp (t * u ^ 2) - peso t u = 0 by simp [peso]; ring] at this
      exact this
    have h3 := (h2.abs).mul_const (Real.exp (R * u))
    simpa using h3

/-- **`cos(√(2t/n)D)^n H₀ → H_t`** uniformemente em discos. -/
theorem tendstoUniformlyOn_G {t : ℝ} (ht : 0 ≤ t) (z0 : ℂ) (r : ℝ) :
    TendstoUniformlyOn (fun n : ℕ => G n (Real.sqrt (2 * t / n))) (H t) atTop (closedBall z0 r) := by
  set R := ‖z0‖ + |r| with hRdef
  have hR : 0 ≤ R := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_int_difC ht hR).eventually (gt_mem_nhds hε)] with n hn z hz
  set a := Real.sqrt (2 * t / n)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hzR : ‖z‖ ≤ R := by
    have h1 := mem_closedBall_iff_norm.mp hz
    have h2 := norm_le_insert' z z0
    have h3 : r ≤ |r| := le_abs_self r
    linarith
  have hb : ∀ u ∈ Ioi (0 : ℝ), ‖(peso t u : ℂ) * Complex.cos (z * u) - (pesoC n a u : ℂ) * Complex.cos (z * u)‖
      ≤ |pesoC n a u - peso t u| * Real.exp (R * u) := by
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_cos_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
    exact mul_le_mul_of_nonneg_right hzR hu0
  have hint : IntegrableOn (fun u => |pesoC n a u - peso t u| * Real.exp (R * u)) (Ioi 0) := by
    refine Integrable.mono' ((ATK.XiPhi.integrableOn_exp_neg_mul
      (160 * Real.exp (|(0 : ℝ)| + (n * a + R) + (|(0 : ℝ)| + (n * a + R)) ^ 2))).add
      (ATK.XiPhi.integrableOn_exp_neg_mul (160 * Real.exp (|t| + R + (|t| + R) ^ 2)))) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ((((continuousOn_pesoC n a).sub (continuousOn_peso t)).abs).mono Ioi_subset_Ici_self).mul
        (by fun_prop : Continuous fun u : ℝ => Real.exp (R * u)).continuousOn
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 ≤ u := le_of_lt hu
      have h1 := pesoC_cota (n := n) ha hR hu0
      have h2 := peso_cota (t := t) (y := R) hR hu0
      have h4 := abs_sub (pesoC n a u) (peso t u)
      have he := Real.exp_pos (R * u)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
      calc |pesoC n a u - peso t u| * Real.exp (R * u)
          ≤ (|pesoC n a u| + |peso t u|) * Real.exp (R * u) := by gcongr
        _ = |pesoC n a u| * Real.exp (R * u) + |peso t u| * Real.exp (R * u) := by ring
        _ ≤ _ := add_le_add h1 h2
  rw [dist_eq_norm, H, G, ← integral_sub (integrable_G t z) (integrable_GC n ha z)]
  calc ‖∫ u in Ioi (0 : ℝ), ((peso t u : ℂ) * Complex.cos (z * u) -
        (pesoC n a u : ℂ) * Complex.cos (z * u))‖
      ≤ ∫ u in Ioi (0 : ℝ), ‖(peso t u : ℂ) * Complex.cos (z * u) -
        (pesoC n a u : ℂ) * Complex.cos (z * u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (0 : ℝ), |pesoC n a u - peso t u| * Real.exp (R * u) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint
          (ae_restrict_of_forall_mem measurableSet_Ioi hb)
    _ < ε := hn

end ATK.CalorCosh

#print axioms ATK.CalorCosh.G_succ
#print axioms ATK.CalorCosh.G_zero
#print axioms ATK.CalorCosh.tendstoUniformlyOn_G
