import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# von Koch (1901), metade "cota de ψ ⇒ RH"

Raiz 1737 do registro mestre: `Identidades.VonKoch1901 : RiemannHypothesis ↔ ∃ C, ∀ x ≥ 2,
|ψ x − x| ≤ C √x log² x` (clay-riemann-proof). Aqui está provada a direção `⟸`, sem hipótese:

* `cota_real`, `psi_sub_isBigO`: da cota nos naturais a `ψ(t) − t = O(t^(1/2+ε))`;
* `M`, `M_differentiableAt`: `M(s) = ∫_1^∞ (ψ(t) − t) t^(−s−1) dt` é holomorfa em `Re s > 1/2`
  (transformada de Mellin da Mathlib);
* `LSeries_vonMangoldt_eq_M`: para `Re s > 1`, `L(Λ, s) = s (M(s) + 1/(s − 1))`
  (soma de Abel `LSeries_eq_mul_integral'`);
* `F1`: `(s − 1) ζ(s)` estendida em `s = 1`, inteira;
* `identidade`: `F1 · s · ((s−1)M + 1) = F1 − (s−1)F1'` em todo `Re s > 1/2` (princípio da identidade);
* `zeta_ne_zero`: nenhum zero de ζ em `Re s > 1/2` (ordem do zero de `F1`);
* `rh_de_cota`, `rh_de_cota_vonKoch1901`: a hipótese de Riemann da Mathlib, pela equação funcional.

A direção `⟹` (RH ⇒ cota) precisa da fórmula explícita truncada e de `N(T)`, e não está aqui.
Por isso a raiz 1737 continua aberta. Nada aqui prova RH: o teorema é uma implicação.
Compilado no pino Lean 4.35.0 / Mathlib 56a00585, axiomas `propext`, `Classical.choice`,
`Quot.sound`.
-/

open Complex Filter Topology Asymptotics Set MeasureTheory
open scoped Chebyshev

namespace ATK.VonKoch

/-- Hipótese de von Koch sobre os naturais (forma da raiz 1737). -/
def CotaPsi (C : ℝ) : Prop :=
  ∀ x : ℕ, 2 ≤ x → |ψ (x:ℝ) - x| ≤ C * Real.sqrt x * Real.log x ^ 2

/-- Da cota nos naturais a uma cota real `|ψ t − t| ≤ |C| √t log² t + 1` para `t ≥ 2`. -/
theorem cota_real {C : ℝ} (h : CotaPsi C) {t : ℝ} (ht : 2 ≤ t) :
    |ψ t - t| ≤ |C| * Real.sqrt t * Real.log t ^ 2 + 1 := by
  have hn : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hfl2 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have hn1 : (1:ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast (show 1 ≤ ⌊t⌋₊ by omega)
  have h1 := h ⌊t⌋₊ hn
  rw [Chebyshev.psi_eq_psi_coe_floor t]
  have hlog : Real.log ⌊t⌋₊ ^ 2 ≤ Real.log t ^ 2 := by
    have h0 : 0 ≤ Real.log ⌊t⌋₊ := Real.log_nonneg hn1
    exact pow_le_pow_left₀ h0 (Real.log_le_log (by linarith) hfl) 2
  have hsq : Real.sqrt ⌊t⌋₊ ≤ Real.sqrt t := Real.sqrt_le_sqrt hfl
  have hA : C * Real.sqrt ⌊t⌋₊ * Real.log ⌊t⌋₊ ^ 2 ≤ |C| * Real.sqrt t * Real.log t ^ 2 := by
    calc C * Real.sqrt ⌊t⌋₊ * Real.log ⌊t⌋₊ ^ 2 ≤ |C| * Real.sqrt ⌊t⌋₊ * Real.log ⌊t⌋₊ ^ 2 := by
          gcongr; exact le_abs_self C
      _ ≤ |C| * Real.sqrt t * Real.log t ^ 2 := by gcongr
  have : |ψ (⌊t⌋₊:ℝ) - t| ≤ |ψ (⌊t⌋₊:ℝ) - ⌊t⌋₊| + |(⌊t⌋₊:ℝ) - t| := by
    calc |ψ (⌊t⌋₊:ℝ) - t| = |(ψ (⌊t⌋₊:ℝ) - ⌊t⌋₊) + ((⌊t⌋₊:ℝ) - t)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h3 : |(⌊t⌋₊:ℝ) - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  linarith

/-- `ψ(t) − t = O(t^(1/2+ε))`. -/
theorem psi_sub_isBigO {C : ℝ} (h : CotaPsi C) {ε : ℝ} (hε : 0 < ε) :
    (fun t : ℝ => ψ t - t) =O[atTop] fun t => t ^ (1/2 + ε) := by
  have hlo := (isLittleO_log_rpow_atTop (half_pos hε)).bound (show (0:ℝ) < 1 by norm_num)
  refine IsBigO.of_bound (|C| + 1) ?_
  filter_upwards [hlo, eventually_ge_atTop (2:ℝ)] with t hl ht
  have ht0 : (0:ℝ) < t := by linarith
  have hpow : 1 ≤ t ^ (1/2 + ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hl' : Real.log t ≤ t ^ (ε/2) := by
    have := hl; rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg ht0.le _)] at this
    exact le_trans (le_abs_self _) this
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hl2 : Real.log t ^ 2 ≤ t ^ ε := by
    calc Real.log t ^ 2 ≤ (t ^ (ε/2)) ^ 2 := pow_le_pow_left₀ hlog0 hl' 2
      _ = t ^ ε := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hs : Real.sqrt t = t ^ (1/2:ℝ) := Real.sqrt_eq_rpow t
  have hmain : Real.sqrt t * Real.log t ^ 2 ≤ t ^ (1/2 + ε) := by
    rw [hs, Real.rpow_add ht0]
    exact mul_le_mul_of_nonneg_left hl2 (Real.rpow_nonneg ht0.le _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
  calc |ψ t - t| ≤ |C| * Real.sqrt t * Real.log t ^ 2 + 1 := cota_real h ht
    _ ≤ |C| * t ^ (1/2 + ε) + t ^ (1/2 + ε) := by
        have := mul_le_mul_of_nonneg_left hmain (abs_nonneg C)
        rw [← mul_assoc] at this; linarith
    _ = (|C| + 1) * t ^ (1/2 + ε) := by ring

/-- `ψ(t) − t` em `t > 1`, zero em `t ≤ 1`, como função complexa. -/
noncomputable def f : ℝ → ℂ := (Ioi (1:ℝ)).indicator fun t => ((ψ t - t : ℝ) : ℂ)

/-- `M(s) = ∫_1^∞ (ψ(t) − t) t^(−s−1) dt`, como transformada de Mellin em `−s`. -/
noncomputable def M (s : ℂ) : ℂ := mellin f (-s)

theorem f_loc : LocallyIntegrableOn f (Ioi 0) := by
  have hg : LocallyIntegrable (fun t : ℝ => ψ t - t) volume :=
    (Chebyshev.psi_mono.locallyIntegrable).sub continuous_id.locallyIntegrable
  have hc : LocallyIntegrableOn (fun t : ℝ => ((ψ t - t : ℝ) : ℂ)) univ volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp (hg.locallyIntegrableOn univ)
  have hc' : LocallyIntegrable (fun t : ℝ => ((ψ t - t : ℝ) : ℂ)) volume :=
    locallyIntegrableOn_univ.mp hc
  exact (hc'.indicator measurableSet_Ioi).locallyIntegrableOn _

theorem f_top {C : ℝ} (h : CotaPsi C) {ε : ℝ} (hε : 0 < ε) :
    f =O[atTop] (· ^ (-(-(1/2 + ε)))) := by
  simp only [neg_neg]
  have h1 := psi_sub_isBigO h hε
  refine IsBigO.of_norm_left ?_
  refine (h1.norm_left).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  rw [f, indicator_of_mem (show t ∈ Ioi (1:ℝ) from ht), Complex.norm_real, Real.norm_eq_abs]

theorem f_bot (b : ℝ) : f =O[𝓝[>] 0] (· ^ (-b)) := by
  refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  have : Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  filter_upwards [this] with t ht
  have hn : t ∉ Ioi (1:ℝ) := fun h' => absurd (mem_Ioi.mp h') (not_lt.mpr (le_of_lt (mem_Iio.mp ht)))
  rw [f, indicator_of_notMem hn]

theorem M_differentiableAt {C : ℝ} (h : CotaPsi C) {s : ℂ} (hs : 1/2 < s.re) :
    DifferentiableAt ℂ M s := by
  set ε := (s.re - 1/2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hd : DifferentiableAt ℂ (mellin f) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (a := -(1/2 + ε)) (b := -s.re - 1) f_loc
      (f_top h hε) (by simp; linarith) (f_bot _) (by simp)
  exact hd.comp s differentiable_neg.differentiableAt

theorem M_convergent {C : ℝ} (h : CotaPsi C) {s : ℂ} (hs : 1/2 < s.re) :
    MellinConvergent f (-s) := by
  set ε := (s.re - 1/2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  exact mellinConvergent_of_isBigO_rpow (a := -(1/2 + ε)) (b := -s.re - 1) f_loc
      (f_top h hε) (by simp; linarith) (f_bot _) (by simp)

theorem sum_vonMangoldt_eq_psi (t : ℝ) :
    ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) = ((ψ t : ℝ) : ℂ) := by
  rw [Chebyshev.psi_eq_sum_Icc, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp only [ArithmeticFunction.map_zero, zero_add]
  push_cast
  rfl

theorem sum_norm_isBigO :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (1:ℝ) := by
  refine IsBigO.of_bound (Real.log 4 + 4) ?_
  filter_upwards with n
  have hs : ∑ k ∈ Finset.Icc 1 n, ‖((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖ = ψ n := by
    have := sum_vonMangoldt_eq_psi n
    rw [Nat.floor_natCast] at this
    have h2 : ∑ k ∈ Finset.Icc 1 n, ‖((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)‖
        = ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k : ℝ) := by
      apply Finset.sum_congr rfl; intro k _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [h2]; exact_mod_cast this
  rw [hs, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Chebyshev.psi_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)

theorem M_eq_integral {s : ℂ} :
    M s = ∫ t in Ioi (1:ℝ), ((ψ t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [M, mellin]
  have : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • f t)
      = (Ioi (1:ℝ)).indicator (fun t : ℝ => ((ψ t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    funext t
    by_cases ht : t ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem ht, f, indicator_of_mem ht, smul_eq_mul, mul_comm]
      congr 2; ring
    · rw [indicator_of_notMem ht, f, indicator_of_notMem ht, smul_zero]
  rw [this, setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
    sup_of_le_right (zero_le_one : (0:ℝ) ≤ 1)]

theorem integrableOn_M {C : ℝ} (h : CotaPsi C) {s : ℂ} (hs : 1/2 < s.re) :
    IntegrableOn (fun t : ℝ => ((ψ t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1:ℝ)) := by
  have h1 := (M_convergent h hs).mono_set (Ioi_subset_Ioi (zero_le_one : (0:ℝ) ≤ 1))
  refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only
  rw [f, indicator_of_mem ht, smul_eq_mul, mul_comm]
  congr 2; ring

theorem integral_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  have : -s + 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have h2 : s - 1 ≠ 0 := by
    intro h0; apply this; linear_combination -h0
  field_simp
  ring

/-- Para `Re s > 1`: `L(Λ, s) = s (M(s) + 1/(s − 1))`. -/
theorem LSeries_vonMangoldt_eq_M {C : ℝ} (h : CotaPsi C) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) s = s * (M s + 1 / (s - 1)) := by
  rw [LSeries_eq_mul_integral' _ zero_le_one (by simpa using hs) sum_norm_isBigO]
  congr 1
  have hsplit : ∀ t ∈ Ioi (1:ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) * (t : ℂ) ^ (-(s + 1))
        = ((ψ t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) + (t : ℂ) ^ (-s) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by
      have : (0:ℝ) < t := lt_trans one_pos ht
      exact_mod_cast this.ne'
    rw [sum_vonMangoldt_eq_psi]
    have hc : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
      have := Complex.cpow_add (1:ℂ) (-(s + 1)) ht0
      rw [Complex.cpow_one] at this
      rw [← this]; ring_nf
    push_cast
    rw [sub_mul, hc]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit,
    integral_add (integrableOn_M h (by linarith))
      (integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos),
    ← M_eq_integral, integral_cpow_neg hs]

/-- `(s − 1) ζ(s)`, estendida por `1` em `s = 1`: função inteira. -/
noncomputable def F1 : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem F1_eq {s : ℂ} (hs : s ≠ 1) : F1 s = (s - 1) * riemannZeta s := by
  rw [F1, Function.update_of_ne hs]

theorem F1_eventuallyEq {s : ℂ} (hs : s ≠ 1) :
    F1 =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (show s ∈ ({1}ᶜ : Set ℂ) from hs)] with z hz
  exact F1_eq hz

theorem F1_continuousAt_one : ContinuousAt F1 1 := by
  rw [F1, continuousAt_update_same]
  have h1 := tendsto_riemannZeta_sub_one_div
  have h2 : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
    rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
  have h3 := (h2.mul h1).const_add 1
  rw [zero_mul, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp
  ring

theorem F1_differentiable : Differentiable ℂ F1 := by
  have h := (differentiableOn_compl_singleton_and_continuousAt_iff (f := F1) (s := univ) (c := 1)
    Filter.univ_mem).mp ⟨fun z hz => ?_, F1_continuousAt_one⟩
  · exact fun z => (h z (mem_univ z)).differentiableAt Filter.univ_mem
  · have hz1 : z ≠ 1 := hz.2
    exact ((((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz1))).congr_of_eventuallyEq
      (F1_eventuallyEq hz1)).differentiableWithinAt

theorem F1_two_ne_zero : F1 2 ≠ 0 := by
  rw [F1_eq (by norm_num)]
  exact mul_ne_zero (by norm_num) (riemannZeta_ne_zero_of_one_lt_re (by norm_num))

theorem deriv_zeta_eq {s : ℂ} (hs : s ≠ 1) :
    deriv riemannZeta s = (deriv F1 s * (s - 1) - F1 s) / (s - 1) ^ 2 := by
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have heq : riemannZeta =ᶠ[𝓝 s] fun z => F1 z / (z - 1) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show s ∈ ({1}ᶜ : Set ℂ) from hs)] with z hz
    have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    rw [F1_eq hz]; field_simp
  rw [heq.deriv_eq]
  have hd := ((F1_differentiable s).hasDerivAt).div ((hasDerivAt_id s).sub_const 1) hs'
  rw [show (fun z => F1 z / (z - 1)) = (F1 / fun x => id x - 1) from rfl, hd.deriv]; simp

/-- Lado esquerdo e direito da identidade continuada. -/
noncomputable def Lado (z : ℂ) : ℂ := F1 z * z * ((z - 1) * M z + 1)
noncomputable def Ladod (z : ℂ) : ℂ := F1 z - (z - 1) * deriv F1 z

theorem identidade_re_gt_one {C : ℝ} (h : CotaPsi C) {z : ℂ} (hz : 1 < z.re) : Lado z = Ladod z := by
  have hz1 : z ≠ 1 := by intro h1; rw [h1] at hz; simp at hz
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hzeta : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
  have hL := LSeries_vonMangoldt_eq_M h hz
  have hR : LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z
      = - deriv riemannZeta z / riemannZeta z :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz
  rw [hR, deriv_zeta_eq hz1] at hL
  have hF : F1 z = (z - 1) * riemannZeta z := F1_eq hz1
  unfold Lado Ladod
  rw [hF] at hL ⊢
  field_simp at hL
  linear_combination (1 - z) * hL

theorem analyticOnNhd_M {C : ℝ} (h : CotaPsi C) :
    AnalyticOnNhd ℂ M {z : ℂ | 1/2 < z.re} :=
  DifferentiableOn.analyticOnNhd (fun z hz => (M_differentiableAt h hz).differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)

theorem identidade {C : ℝ} (h : CotaPsi C) : EqOn Lado Ladod {z : ℂ | 1/2 < z.re} := by
  have hF : AnalyticOnNhd ℂ F1 univ := fun z _ => F1_differentiable.analyticAt z
  have hdF : AnalyticOnNhd ℂ (deriv F1) univ := fun z _ => (F1_differentiable.analyticAt z).deriv
  have hM := analyticOnNhd_M h
  have hL : AnalyticOnNhd ℂ Lado {z : ℂ | 1/2 < z.re} := fun z hz =>
    ((hF z trivial).mul analyticAt_id).mul (((analyticAt_id.sub analyticAt_const).mul (hM z hz)).add
      analyticAt_const)
  have hR : AnalyticOnNhd ℂ Ladod {z : ℂ | 1/2 < z.re} := fun z hz =>
    (hF z trivial).sub ((analyticAt_id.sub analyticAt_const).mul (hdF z trivial))
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR
    (convex_halfSpace_re_gt (1/2)).isPreconnected (z₀ := 2) (by norm_num) ?_
  have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [this] with z hz
  exact identidade_re_gt_one h hz

/-- **Sem zeros em `Re s > 1/2`** sob a cota de von Koch. -/
theorem zeta_ne_zero {C : ℝ} (h : CotaPsi C) {ρ : ℂ} (hρ : 1/2 < ρ.re) (h1 : ρ ≠ 1) :
    riemannZeta ρ ≠ 0 := by
  intro hz
  have hF0 : F1 ρ = 0 := by rw [F1_eq h1, hz, mul_zero]
  have hAn : AnalyticAt ℂ F1 ρ := F1_differentiable.analyticAt ρ
  have hnot : ¬ ∀ᶠ z in 𝓝 ρ, F1 z = 0 := by
    intro hev
    have hAU : AnalyticOnNhd ℂ F1 univ := fun z _ => F1_differentiable.analyticAt z
    have hEq : EqOn F1 0 univ :=
      hAU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ρ) hev
    exact F1_two_ne_zero (hEq (mem_univ 2))
  obtain ⟨n, g, hg, hgρ, heq⟩ := hAn.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot
  have hn : n ≠ 0 := by
    rintro rfl
    have := heq.self_of_nhds
    simp only [pow_zero, one_smul] at this
    rw [hF0] at this; exact hgρ this.symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  -- derivada de F1 perto de ρ
  have hgev : ∀ᶠ z in 𝓝 ρ, AnalyticAt ℂ g z := hg.eventually_analyticAt
  have hderiv : ∀ᶠ z in 𝓝 ρ, deriv F1 z =
      ((m:ℂ) + 1) * (z - ρ) ^ m * g z + (z - ρ) ^ (m + 1) * deriv g z := by
    filter_upwards [heq.eventually_nhds, hgev] with z hz hgz
    have hEq : F1 =ᶠ[𝓝 z] fun w => (w - ρ) ^ (m + 1) * g w := by
      filter_upwards [hz] with w hw; rw [hw, smul_eq_mul]
    rw [hEq.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ => (w - ρ) ^ (m + 1)) (((m:ℂ) + 1) * (z - ρ) ^ m) z := by
      have h0 := (hasDerivAt_pow (m + 1) (z - ρ)).comp z ((hasDerivAt_id z).sub_const ρ)
      have h2 : HasDerivAt (fun w : ℂ => (w - ρ) ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * (z - ρ) ^ m * 1) z := by
        simpa [Function.comp_def] using h0
      exact h2.congr_deriv (by push_cast; ring)
    have hd : HasDerivAt (fun w => (w - ρ) ^ (m + 1) * g w)
        (((m:ℂ) + 1) * (z - ρ) ^ m * g z + (z - ρ) ^ (m + 1) * deriv g z) z :=
      hd1.mul hgz.differentiableAt.hasDerivAt
    rw [hd.deriv]
  have hU : {z : ℂ | 1/2 < z.re} ∈ 𝓝 ρ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hρ
  -- função contínua que se anula no furo
  set T : ℂ → ℂ := fun z => (z - 1) * ((m:ℂ) + 1) * g z
      - (z - ρ) * (g z - g z * z * ((z - 1) * M z + 1) - (z - 1) * deriv g z) with hT
  have hTcont : ContinuousAt T ρ := by
    have hgc : ContinuousAt g ρ := hg.continuousAt
    have hdgc : ContinuousAt (deriv g) ρ := hg.deriv.continuousAt
    have hMc : ContinuousAt M ρ := (M_differentiableAt h hρ).continuousAt
    simp only [hT]
    fun_prop
  have hTzero : ∀ᶠ z in 𝓝[≠] ρ, T z = 0 := by
    have hev : ∀ᶠ z in 𝓝 ρ, z ∈ {z : ℂ | 1/2 < z.re} ∧ F1 z = (z - ρ) ^ (m + 1) • g z ∧
        deriv F1 z = ((m:ℂ) + 1) * (z - ρ) ^ m * g z + (z - ρ) ^ (m + 1) * deriv g z := by
      filter_upwards [hU, heq, hderiv] with z a b c using ⟨a, b, c⟩
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with z ⟨hzU, hF, hdF⟩ hzρ
    have hid := identidade h hzU
    unfold Lado Ladod at hid
    rw [hF, hdF, smul_eq_mul] at hid
    have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
    have hpow : (z - ρ) ^ m ≠ 0 := pow_ne_zero _ hzρ'
    simp only [hT]
    apply mul_left_cancel₀ hpow
    rw [mul_zero]
    linear_combination hid
  have hlim1 : Tendsto T (𝓝[≠] ρ) (𝓝 (T ρ)) := hTcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto T (𝓝[≠] ρ) (𝓝 0) := tendsto_const_nhds.congr' (EventuallyEq.symm hTzero)
  have hT0 : T ρ = 0 := tendsto_nhds_unique hlim1 hlim2
  simp only [hT, sub_self, zero_mul, sub_zero] at hT0
  have hρ1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hm : (m:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  exact (mul_ne_zero (mul_ne_zero hρ1 hm) hgρ) hT0

/-- **von Koch, metade "cota ⇒ RH"**: se `|ψ(x) − x| ≤ C √x log² x` para todo natural `x ≥ 2`,
então vale a hipótese de Riemann (enunciado da Mathlib). -/
theorem rh_de_cota {C : ℝ} (h : CotaPsi C) : RiemannHypothesis := by
  intro s hs htriv h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set w := 1 - s with hwdef
    have hw : 1/2 < w.re := by rw [hwdef, Complex.sub_re, Complex.one_re]; linarith
    have hs0 : s ≠ 0 := by
      rintro rfl; rw [riemannZeta_zero] at hs; norm_num at hs
    have hw1 : w ≠ 1 := by
      intro h'; apply hs0; rw [hwdef] at h'; linear_combination -h'
    have hwn : ∀ n : ℕ, w ≠ -n := by
      intro n hn
      have := congrArg Complex.re hn
      simp only [Complex.neg_re, Complex.natCast_re] at this
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hfe := riemannZeta_one_sub hwn hw1
    rw [show 1 - w = s by rw [hwdef]; ring, hs] at hfe
    have hcos : Complex.cos (Real.pi * w / 2) ≠ 0 := by
      intro hc
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hwk : w = 2 * k + 1 := by
        have := hk; field_simp at this; linear_combination this
      have hre : w.re = 2 * k + 1 := by rw [hwk]; simp
      have hk0 : 0 ≤ k := by
        by_contra hneg; push Not at hneg
        have : (k:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        linarith
      have hsk : s = -2 * k := by rw [hwdef] at hwk; linear_combination -hwk
      rcases hk0.eq_or_lt with hk' | hk'
      · apply hs0; rw [hsk, ← hk']; simp
      · apply htriv
        refine ⟨(k - 1).toNat, ?_⟩
        rw [hsk]
        have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        have h3 : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by exact_mod_cast this
        rw [h3]; ring
    have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have h2pi : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not
      intro h0; exfalso; have : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero this h0
    have hzw : riemannZeta w = 0 := by
      have := hfe.symm
      rcases mul_eq_zero.mp this with h4 | h4
      · exfalso
        exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h2pi) hG) hcos) h4
      · exact h4
    exact zeta_ne_zero h hw hw1 hzw
  · exact zeta_ne_zero h hgt h1 hs

/-- Ponte para a forma da raiz 1737 (`psi x = Σ_{n ≤ x} Λ n` sobre `range (x+1)`). -/
theorem sum_range_eq_psi (x : ℕ) :
    ∑ n ∈ Finset.range (x + 1), ArithmeticFunction.vonMangoldt n = ψ (x : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  congr 1; ext n; simp

/-- **Direção ⟸ de `VonKoch1901`**, no enunciado da raiz 1737 (clay-riemann-proof,
`Identidades.VonKoch1901`). -/
theorem rh_de_cota_vonKoch1901
    (h : ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x →
      |∑ n ∈ Finset.range (x + 1), ArithmeticFunction.vonMangoldt n - x|
        ≤ C * Real.sqrt x * Real.log x ^ 2) : RiemannHypothesis := by
  obtain ⟨C, hC⟩ := h
  exact rh_de_cota (C := C) fun x hx => by rw [← sum_range_eq_psi]; exact hC x hx

end ATK.VonKoch

