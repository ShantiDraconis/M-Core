import ATK.ZeroClasses.Hadamard

/-!
# Hadamard geral, parte 3: o núcleo (`f = P·e^g` com crescimentos `≤ K R^{7/4}` ⇒ `g` afim)

Mesma prova de `ATK.ZeroClasses.Hadamard` (rodada 33), com `ξ`, `Pcan` e as cotas trocadas por
hipóteses: média de `log⁺|e^g|` (Jensen da Mathlib para `P`), Poisson, Borel–Carathéodory, Cauchy duas vezes,
e `R^{7/4}/R² → 0`.
-/

open Complex Set Filter Topology Metric Real
open scoped Real

namespace ATK.HG

open ATK.ZeroClasses.Hadamard

/-- As hipóteses do núcleo. -/
structure Nucleo (f P g : ℂ → ℂ) (K : ℝ) : Prop where
  df : Differentiable ℂ f
  dP : Differentiable ℂ P
  dg : Differentiable ℂ g
  eq : ∀ z, f z = P z * cexp (g z)
  P0 : P 0 = 1
  zP : ∀ R, ({z | P z = 0} ∩ closedBall (0 : ℂ) R).Countable
  K0 : 0 ≤ K
  cf : ∀ z, 2 ≤ ‖z‖ → log⁺ ‖f z‖ ≤ K * ‖z‖ ^ (7 / 4 : ℝ)
  cP : ∀ z, log⁺ ‖P z‖ ≤ K * ‖z‖ ^ (7 / 4 : ℝ)

variable {f P g : ℂ → ℂ} {K : ℝ}

theorem media_posLog_exp_le' (h : Nucleo f P g K) {R : ℝ} (hR : 2 ≤ R) :
    circleAverage (fun z => log⁺ ‖cexp (g z)‖) 0 R ≤ 2 * K * R ^ (7 / 4 : ℝ) := by
  have hR0 : 0 < R := by linarith
  have habs : |R| = R := abs_of_pos hR0
  have hcF : Continuous (fun z => log⁺ ‖cexp (g z)‖) := by
    have := h.dg.continuous
    fun_prop
  have hcX : Continuous (fun z => log⁺ ‖f z‖) := by
    have := h.df.continuous
    fun_prop
  have hcP : Continuous (fun z => log⁺ ‖P z‖) := by
    have := h.dP.continuous
    fun_prop
  have hFi : CircleIntegrable (fun z => log⁺ ‖cexp (g z)‖) 0 R := hcF.continuousOn.circleIntegrable'
  have hXi : CircleIntegrable (fun z => log⁺ ‖f z‖) 0 R := hcX.continuousOn.circleIntegrable'
  have hPi : CircleIntegrable (fun z => log⁺ ‖P z‖) 0 R := hcP.continuousOn.circleIntegrable'
  have hLi : CircleIntegrable (fun z => Real.log ‖P z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm (fun z _ => (h.dP.analyticAt z).meromorphicAt)
  have eInv : (fun z => log⁺ ‖(P z)⁻¹‖) = (fun z => log⁺ ‖P z‖) - (fun z => Real.log ‖P z‖) := by
    funext z
    simp only [Pi.sub_apply, norm_inv]
    linarith [Real.posLog_sub_posLog_inv (x := ‖P z‖)]
  have hIi : CircleIntegrable (fun z => log⁺ ‖(P z)⁻¹‖) 0 R := by
    rw [eInv]
    exact hPi.sub hLi
  have ha : circleAverage (fun z => log⁺ ‖cexp (g z)‖) 0 R ≤
      circleAverage ((fun z => log⁺ ‖f z‖) + (fun z => log⁺ ‖(P z)⁻¹‖)) 0 R := by
    refine media_mono_fora (S := {z | P z = 0} ∩ closedBall (0 : ℂ) |R|) hR0.ne' hFi
      (hXi.add hIi) (h.zP |R|) (fun z hz hzS => ?_)
    · have hP : P z ≠ 0 := fun h0 => hzS ⟨h0, sphere_subset_closedBall hz⟩
      have he : cexp (g z) = f z * (P z)⁻¹ := by
        rw [h.eq z]
        field_simp
      simp only [Pi.add_apply]
      rw [he, norm_mul]
      exact Real.posLog_mul
  have hb : circleAverage ((fun z => log⁺ ‖f z‖) + (fun z => log⁺ ‖(P z)⁻¹‖)) 0 R =
      circleAverage (fun z => log⁺ ‖f z‖) 0 R + circleAverage (fun z => log⁺ ‖P z‖) 0 R -
        circleAverage (fun z => Real.log ‖P z‖) 0 R := by
    rw [circleAverage_add hXi hIi, eInv, circleAverage_sub hPi hLi]
    ring
  have hd : 0 ≤ circleAverage (fun z => Real.log ‖P z‖) 0 R := by
    have han : AnalyticOnNhd ℂ P (closedBall 0 |R|) := fun z _ => h.dP.analyticAt z
    have hJ := han.circleAverage_log_norm hR0.ne' (by rw [h.P0]; norm_num)
    rw [hJ, h.P0, norm_one, Real.log_one, add_zero]
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) |R|
    · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg han u) ?_
      rw [mem_closedBall_zero_iff, habs] at hu
      rcases (norm_nonneg u).eq_or_lt with h0 | h0
      · have : u = 0 := norm_eq_zero.mp h0.symm
        rw [this, sub_zero, norm_zero, inv_zero, mul_zero, Real.log_zero]
      · apply Real.log_nonneg
        rw [zero_sub, norm_neg, ← div_eq_mul_inv, le_div_iff₀ h0, one_mul]
        exact hu
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
      simp
  have he : circleAverage (fun z => log⁺ ‖f z‖) 0 R ≤ K * R ^ (7 / 4 : ℝ) :=
    circleAverage_mono_on_of_le_circle hXi (fun z hz => by
      rw [mem_sphere_zero_iff_norm, habs] at hz
      have := h.cf z (by rw [hz]; exact hR)
      rwa [hz] at this)
  have hf : circleAverage (fun z => log⁺ ‖P z‖) 0 R ≤ K * R ^ (7 / 4 : ℝ) :=
    circleAverage_mono_on_of_le_circle hPi (fun z hz => by
      rw [mem_sphere_zero_iff_norm, habs] at hz
      have := h.cP z
      rwa [hz] at this)
  calc circleAverage (fun z => log⁺ ‖cexp (g z)‖) 0 R
      ≤ _ := ha
    _ = _ := hb
    _ ≤ K * R ^ (7 / 4 : ℝ) + K * R ^ (7 / 4 : ℝ) - 0 := by linarith
    _ = 2 * K * R ^ (7 / 4 : ℝ) := by ring

theorem re_g_le' (h : Nucleo f P g K) {R : ℝ} (hR : 2 ≤ R) {w : ℂ} (hw : ‖w‖ ≤ R / 2) :
    (g w).re ≤ 3 * (2 * K * R ^ (7 / 4 : ℝ)) := by
  have hR0 : 0 < R := by linarith
  have habs : |R| = R := abs_of_pos hR0
  have hwb : w ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
  have hP := (h.dg.diffContOnCl (s := ball 0 R)).circleAverage_poissonKernel_smul hwb
  have hkc : ContinuousOn (poissonKernel 0 w) (sphere 0 |R|) := by
    rw [habs]
    intro z hz
    have hzw : z - 0 - (w - 0) ≠ 0 := by
      intro h
      have : z = w := by linear_combination h
      rw [mem_sphere_zero_iff_norm] at hz
      rw [this] at hz
      linarith
    unfold poissonKernel
    refine ContinuousAt.continuousWithinAt ?_
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hzw)
  have hint : CircleIntegrable (poissonKernel 0 w • g) 0 R :=
    ContinuousOn.circleIntegrable' (hkc.smul h.dg.continuous.continuousOn)
  have hre := Complex.reCLM.circleAverage_comp_comm hint
  rw [hP] at hre
  have e : (Complex.reCLM ∘ (poissonKernel 0 w • g)) = fun z => poissonKernel 0 w z * (g z).re := by
    funext z
    simp
  rw [e] at hre
  have hcF : Continuous (fun z => log⁺ ‖cexp (g z)‖) := by
    have := h.dg.continuous
    fun_prop
  have hint1 : CircleIntegrable (fun z => poissonKernel 0 w z * (g z).re) 0 R := by
    have := (hkc.mul ((Complex.continuous_re.comp h.dg.continuous).continuousOn))
    exact this.circleIntegrable'
  have hint2 : CircleIntegrable ((3 : ℝ) • fun z => log⁺ ‖cexp (g z)‖) 0 R :=
    (hcF.continuousOn.circleIntegrable').smul _
  have hmono := circleAverage_mono hint1 hint2 (fun z hz => by
    rw [habs] at hz
    obtain ⟨k0, k3⟩ := nucleo_cotas hR0 hw hz
    simp only [Pi.smul_apply, smul_eq_mul]
    have hl : log⁺ ‖cexp (g z)‖ = max 0 (g z).re := by
      rw [show log⁺ ‖cexp (g z)‖ = max 0 (Real.log ‖cexp (g z)‖) from rfl, Complex.norm_exp,
        Real.log_exp]
    rw [hl]
    have hm0 : 0 ≤ max 0 (g z).re := le_max_left _ _
    calc poissonKernel 0 w z * (g z).re ≤ poissonKernel 0 w z * max 0 (g z).re :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) k0
      _ ≤ 3 * max 0 (g z).re := mul_le_mul_of_nonneg_right k3 hm0)
  rw [circleAverage_smul, smul_eq_mul] at hmono
  have hA := media_posLog_exp_le' h hR
  have : (g w).re = circleAverage (fun z => poissonKernel 0 w z * (g z).re) 0 R := by
    rw [hre]
    rfl
  rw [this]
  linarith

theorem norm_g_le' (h : Nucleo f P g K) {R : ℝ} (hR : 2 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R / 4) :
    ‖g z‖ ≤ 2 * (3 * (2 * K * R ^ (7 / 4 : ℝ)) + 1) + 3 * ‖g 0‖ := by
  have hR0 : 0 < R := by linarith
  set M := 3 * (2 * K * R ^ (7 / 4 : ℝ)) + 1 with hMdef
  have hM : 0 < M := by
    have := Real.rpow_nonneg hR0.le (7 / 4 : ℝ)
    have := h.K0
    positivity
  have hmaps : MapsTo g (ball 0 (R / 2)) {z | z.re ≤ M} := fun w hw => by
    show (g w).re ≤ M
    have := re_g_le' h hR (w := w) (by rw [mem_ball_zero_iff] at hw; linarith)
    linarith
  have hzb : z ∈ ball (0 : ℂ) (R / 2) := mem_ball_zero_iff.mpr (by linarith)
  have hBC := Complex.borelCaratheodory hM h.dg.differentiableOn hmaps (by linarith) hzb
  have hd : 0 < R / 2 - ‖z‖ := by linarith
  have h1 : 2 * M * ‖z‖ / (R / 2 - ‖z‖) ≤ 2 * M := by
    rw [div_le_iff₀ hd]
    nlinarith [norm_nonneg z]
  have h2 : ‖g 0‖ * (R / 2 + ‖z‖) / (R / 2 - ‖z‖) ≤ 3 * ‖g 0‖ := by
    rw [div_le_iff₀ hd]
    nlinarith [norm_nonneg (g 0), norm_nonneg z]
  linarith

theorem deriv_g_diff (h : Nucleo f P g K) : Differentiable ℂ (deriv g) :=
  fun z => ((h.dg.analyticAt z).deriv).differentiableAt

theorem norm_g2_le' (h : Nucleo f P g K) {R : ℝ} (hR : 2 ≤ R) {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ R / 8) :
    ‖deriv (deriv g) z₀‖ ≤ 1024 * (2 * (3 * (2 * K * R ^ (7 / 4 : ℝ)) + 1) + 3 * ‖g 0‖) / R ^ 2 := by
  set B := 2 * (3 * (2 * K * R ^ (7 / 4 : ℝ)) + 1) + 3 * ‖g 0‖ with hB
  have hR0 : 0 < R := by linarith
  have h1 : ∀ w ∈ sphere z₀ (R / 32), ‖deriv g w‖ ≤ B / (R / 32) := by
    intro w hw
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) h.dg.diffContOnCl ?_
    intro u hu
    apply norm_g_le' h hR
    rw [mem_sphere_iff_norm] at hu hw
    calc ‖u‖ = ‖(u - w) + ((w - z₀) + z₀)‖ := by ring_nf
      _ ≤ ‖u - w‖ + (‖w - z₀‖ + ‖z₀‖) := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ R / 4 := by linarith
  have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < R / 32)
    (deriv_g_diff h).diffContOnCl h1
  calc ‖deriv (deriv g) z₀‖ ≤ B / (R / 32) / (R / 32) := h2
    _ = 1024 * B / R ^ 2 := by field_simp; ring

theorem g2_zero' (h : Nucleo f P g K) (z₀ : ℂ) : deriv (deriv g) z₀ = 0 := by
  set c := 2 + 3 * ‖g 0‖ with hc
  have hlim : Tendsto (fun R : ℝ => 1024 * (2 * (3 * (2 * K * R ^ (7 / 4 : ℝ)) + 1) + 3 * ‖g 0‖) / R ^ 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => R ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
    have h2 : Tendsto (fun R : ℝ => R ^ (-(2 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
    have h3 := (h1.const_mul (12288 * K)).add (h2.const_mul (1024 * c))
    simp only [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have e1 : R ^ (-(1 / 4 : ℝ)) = R ^ (7 / 4 : ℝ) / R ^ 2 := by
      rw [show (-(1 / 4 : ℝ)) = 7 / 4 - 2 by norm_num, Real.rpow_sub hR, Real.rpow_two]
    have e2 : R ^ (-(2 : ℝ)) = 1 / R ^ 2 := by
      rw [Real.rpow_neg hR.le, Real.rpow_two, one_div]
    rw [e1, e2, hc]
    field_simp
    ring
  have hev : ∀ᶠ R in atTop, ‖deriv (deriv g) z₀‖ ≤
      1024 * (2 * (3 * (2 * K * R ^ (7 / 4 : ℝ)) + 1) + 3 * ‖g 0‖) / R ^ 2 := by
    filter_upwards [eventually_ge_atTop (max 2 (8 * ‖z₀‖))] with R hR
    exact norm_g2_le' h (le_of_max_le_left hR) (by have := le_of_max_le_right hR; linarith)
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim hev)

/-- **`g` é afim.** -/
theorem g_afim' (h : Nucleo f P g K) (z : ℂ) : g z = g 0 + deriv g 0 * z := by
  have hc := is_const_of_deriv_eq_zero (deriv_g_diff h) (g2_zero' h)
  set B := deriv g 0 with hB
  have hh : ∀ x, HasDerivAt (fun z => g z - B * z) 0 x := by
    intro x
    have := ((h.dg x).hasDerivAt).sub ((hasDerivAt_id' x).const_mul B)
    convert this using 1
    rw [hc x 0]
    ring
  have h' := is_const_of_deriv_eq_zero (fun x => (hh x).differentiableAt) (fun x => (hh x).deriv) z 0
  simp only [mul_zero, sub_zero] at h'
  linear_combination h'

end ATK.HG

#print axioms ATK.HG.g_afim'
