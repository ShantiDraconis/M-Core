import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Lema de Landau (derivada logarítmica local) a partir da Mathlib

Prova direta no pino 4.35, sem Jensen: remoção dos zeros de `closedBall s₀ (R/2)` com
`MeromorphicOn.extract_zeros_poles`, princípio do máximo (`Complex.norm_le_of_forall_mem_frontier_norm_le`),
logaritmo holomorfo por primitiva no disco (`DifferentiableOn.isExactOn_ball`), Borel–Carathéodory
(`Complex.borelCaratheodory_zero`) e a estimativa de Cauchy (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`).

* `fatora`: `f = (∏ (z − ρ)^{d ρ}) · g` em `ball s₀ (2R)`, `g` sem zeros em `closedBall s₀ r`.
* `razao_g`: `‖g w‖ ≤ M ‖g s₀‖` em `closedBall s₀ R`.
* `log_holo`: `g = g s₀ · exp H`, `H′ = g′/g`, `H s₀ = 0`.
* `deriv_H`: `‖H′(z)‖ ≤ 48 A / R` para `‖z − s₀‖ ≤ R/4` quando `Re H ≤ A`.
* `landau`: `‖f′/f(z) − Σ_ρ d_ρ/(z − ρ)‖ ≤ 48 log M / R`.
-/

open Complex Metric Set Filter Topology

namespace ATK.DLVP

/-- Igualdade em conjunto codiscreto de um aberto, mais continuidade, dá igualdade pontual. -/
theorem eqOn_of_codiscrete {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (h : f =ᶠ[codiscreteWithin U] g) :
    EqOn f g U := by
  intro x hx
  have h1 := (mem_codiscreteWithin.mp h) x hx
  have hev : ∀ᶠ w in 𝓝[≠] x, f w = g w := by
    rw [Filter.disjoint_principal_right] at h1
    have hU' : U ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)
    filter_upwards [h1, hU'] with w hw hwU
    by_contra hne
    exact hw ⟨hwU, hne⟩
  have tf : Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
    ((hf x hx).continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  have tg : Tendsto g (𝓝[≠] x) (𝓝 (g x)) :=
    ((hg x hx).continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique tf (tg.congr' (hev.mono fun _ h => h.symm))

/-- **Remoção dos zeros num disco** para `f` inteira com `f s₀ ≠ 0`: `f = P · g` em `ball s₀ (2R)`,
com `P` o produto dos fatores `(z − ρ)^{d ρ}` dos zeros em `closedBall s₀ r` e `g` analítica sem
zeros em `closedBall s₀ r ∩ ball s₀ (2R)`. -/
theorem fatora {f : ℂ → ℂ} (hf : Differentiable ℂ f) {s₀ : ℂ} (hf0 : f s₀ ≠ 0) {R : ℝ}
    (hR : 0 < R) (r : ℝ) :
    ∃ (S : Finset ℂ) (d : ℂ → ℕ) (g : ℂ → ℂ),
      AnalyticOnNhd ℂ g (ball s₀ (2 * R)) ∧
      (∀ z ∈ ball s₀ (2 * R), z ∈ closedBall s₀ r → g z ≠ 0) ∧
      (∀ ρ ∈ S, ρ ∈ closedBall s₀ r ∧ f ρ = 0 ∧ 1 ≤ d ρ) ∧
      (∀ ρ, ρ ∈ closedBall s₀ r → ρ ∈ ball s₀ (2 * R) → f ρ = 0 → ρ ∈ S) ∧
      ∀ z ∈ ball s₀ (2 * R), f z = (∏ ρ ∈ S, (z - ρ) ^ d ρ) * g z := by
  set U := ball s₀ (2 * R)
  have hfa : AnalyticOnNhd ℂ f U := fun z _ => hf.analyticAt z
  have hm : MeromorphicOn f U := hfa.meromorphicOn
  have hs0U : s₀ ∈ U := mem_ball_self (by linarith)
  have hord : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro ⟨u, hu⟩
    refine hm.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball _ _).isPreconnected hs0U hu ?_
    rw [(hf.analyticAt s₀).meromorphicOrderAt_eq]
    simp [(hf.analyticAt s₀).analyticOrderAt_eq_zero.mpr hf0]
  have hfin : (MeromorphicOn.divisor f U).support.Finite :=
    MeromorphicOn.divisor_ball_support_finite (fun z _ => (hf.analyticAt z).meromorphicAt)
  obtain ⟨g₀, hg₀, hg₀ne, heq⟩ := hm.extract_zeros_poles hord hfin
  set D := MeromorphicOn.divisor f U
  set T := hfin.toFinset
  have hDnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa u
  -- pointwise identity on `U`
  have hprod : ∀ z, (∏ᶠ u, (· - u) ^ D u : ℂ → ℂ) z = ∏ u ∈ T, (z - u) ^ (D u).toNat := by
    intro z
    rw [finprod_eq_prod_of_mulSupport_subset (s := T)]
    · rw [Finset.prod_apply]
      refine Finset.prod_congr rfl fun u _ => ?_
      simp only [Pi.pow_apply]
      rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn u)]
    · intro u hu
      rw [Set.Finite.coe_toFinset, Function.mem_support]
      intro h0; apply hu; simp [h0]
  have hpt : EqOn f (fun z => (∏ u ∈ T, (z - u) ^ (D u).toNat) * g₀ z) U := by
    refine eqOn_of_codiscrete isOpen_ball (hf.continuous.continuousOn)
      ((Continuous.continuousOn (by fun_prop)).mul hg₀.continuousOn) ?_
    refine heq.trans (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.smul_apply', smul_eq_mul, hprod]
  -- inner and outer zeros
  classical
  set S := T.filter (· ∈ closedBall s₀ r)
  refine ⟨S, fun u => (D u).toNat,
    fun z => (∏ u ∈ T.filter (· ∉ closedBall s₀ r), (z - u) ^ (D u).toNat) * g₀ z,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)).mul
      (hg₀ z hz)
  · intro z hz hzr
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun u hu => pow_ne_zero _ ?_) (hg₀ne ⟨z, hz⟩)
    rintro h; rw [sub_eq_zero] at h; subst h
    exact (Finset.mem_filter.mp hu).2 hzr
  · intro ρ hρ
    obtain ⟨hρT, hρr⟩ := Finset.mem_filter.mp hρ
    have hsupp : D ρ ≠ 0 := by simpa [T] using hρT
    have hρU : ρ ∈ U := D.supportWithinDomain hsupp
    have hpos : 0 < D ρ := lt_of_le_of_ne (hDnn ρ) (Ne.symm hsupp)
    have hnat : 1 ≤ (D ρ).toNat := by omega
    refine ⟨hρr, ?_, hnat⟩
    rw [hpt hρU]
    show (∏ u ∈ T, (ρ - u) ^ (D u).toNat) * g₀ ρ = 0
    rw [Finset.prod_eq_zero hρT (by rw [sub_self]; exact zero_pow (by omega)), zero_mul]
  · intro ρ hρr hρU hρ0
    refine Finset.mem_filter.mpr ⟨?_, hρr⟩
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    rw [MeromorphicOn.divisor_apply hm hρU, (hf.analyticAt ρ).meromorphicOrderAt_eq]
    have h1 : analyticOrderAt f ρ ≠ 0 := by
      rw [ne_eq, (hf.analyticAt ρ).analyticOrderAt_eq_zero]; simpa using hρ0
    have h2 : analyticOrderAt f ρ ≠ ⊤ := by
      have := hord ⟨ρ, hρU⟩
      rwa [(hf.analyticAt ρ).meromorphicOrderAt_eq, ne_eq, ENat.map_eq_top_iff] at this
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h2
    rw [← hn] at h1 ⊢
    simp only [ENat.map_natCast, WithTop.untop₀_coe, ne_eq, Nat.cast_eq_zero]
    exact_mod_cast h1
  · intro z hz
    rw [hpt hz]
    show (∏ u ∈ T, (z - u) ^ (D u).toNat) * g₀ z = _
    rw [← Finset.prod_filter_mul_prod_filter_not T (· ∈ closedBall s₀ r)]
    ring


/-- Máximo do módulo relativo, depois de tirar os zeros de dentro. -/
theorem razao_g {f g : ℂ → ℂ} {S : Finset ℂ} {d : ℂ → ℕ} {s₀ : ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (ball s₀ (2 * R))) (hf0 : f s₀ ≠ 0)
    (hS : ∀ ρ ∈ S, ρ ∈ closedBall s₀ (R / 2))
    (heq : ∀ z ∈ ball s₀ (2 * R), f z = (∏ ρ ∈ S, (z - ρ) ^ d ρ) * g z)
    (hM : ∀ w ∈ sphere s₀ R, ‖f w‖ ≤ M * ‖f s₀‖) :
    ∀ w ∈ closedBall s₀ R, ‖g w‖ ≤ M * ‖g s₀‖ := by
  have hs0 : s₀ ∈ ball s₀ (2 * R) := mem_ball_self (by linarith)
  have hP0 : (∏ ρ ∈ S, (s₀ - ρ) ^ d ρ) ≠ 0 := by
    intro h; apply hf0; rw [heq s₀ hs0, h, zero_mul]
  have hsph : ∀ w ∈ sphere s₀ R, ‖g w‖ ≤ M * ‖g s₀‖ := by
    intro w hw
    have hwB : w ∈ ball s₀ (2 * R) := by
      rw [mem_sphere] at hw; rw [mem_ball]; linarith
    have hfac : ∀ ρ ∈ S, ‖s₀ - ρ‖ ≤ ‖w - ρ‖ := by
      intro ρ hρ
      have h1 := hS ρ hρ; rw [mem_closedBall, dist_eq_norm] at h1
      rw [mem_sphere, dist_eq_norm] at hw
      have h2 : ‖w - s₀‖ ≤ ‖w - ρ‖ + ‖s₀ - ρ‖ := by
        have := norm_sub_le (w - ρ) (s₀ - ρ); simpa using this
      have h3 : ‖ρ - s₀‖ = ‖s₀ - ρ‖ := norm_sub_rev _ _
      linarith
    have hPle : ‖∏ ρ ∈ S, (s₀ - ρ) ^ d ρ‖ ≤ ‖∏ ρ ∈ S, (w - ρ) ^ d ρ‖ := by
      rw [norm_prod, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ρ hρ => by
        rw [norm_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hfac ρ hρ) _
    have hPpos : 0 < ‖∏ ρ ∈ S, (s₀ - ρ) ^ d ρ‖ := norm_pos_iff.mpr hP0
    have h1 := hM w hw
    rw [heq w hwB, heq s₀ hs0, norm_mul, norm_mul] at h1
    have hg0 : 0 ≤ ‖g w‖ := norm_nonneg _
    have hM0 : 0 ≤ M * ‖g s₀‖ := by
      by_contra hneg; push Not at hneg
      nlinarith [mul_nonneg (norm_nonneg (∏ ρ ∈ S, (w - ρ) ^ d ρ)) hg0]
    by_contra hlt; push Not at hlt
    have : ‖∏ ρ ∈ S, (s₀ - ρ) ^ d ρ‖ * (M * ‖g s₀‖) <
        ‖∏ ρ ∈ S, (w - ρ) ^ d ρ‖ * ‖g w‖ :=
      calc _ < ‖∏ ρ ∈ S, (s₀ - ρ) ^ d ρ‖ * ‖g w‖ := mul_lt_mul_of_pos_left hlt hPpos
        _ ≤ _ := mul_le_mul_of_nonneg_right hPle hg0
    nlinarith
  intro w hw
  have hdc : DiffContOnCl ℂ g (ball s₀ R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']
    intro z hz
    refine (hg z ?_).differentiableAt.differentiableWithinAt
    rw [mem_closedBall] at hz; rw [mem_ball]; linarith
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc
    (fun z hz => hsph z (by rwa [frontier_ball _ hR.ne'] at hz)) (by rwa [closure_ball _ hR.ne'])

/-- Logaritmo holomorfo de `g / g s₀` no disco onde `g` não se anula. -/
theorem log_holo {g : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hg : AnalyticOnNhd ℂ g (ball s₀ r))
    (hne : ∀ z ∈ ball s₀ r, g z ≠ 0) (hs0 : s₀ ∈ ball s₀ r) :
    ∃ H : ℂ → ℂ, H s₀ = 0 ∧ (∀ z ∈ ball s₀ r, HasDerivAt H (deriv g z / g z) z) ∧
      ∀ z ∈ ball s₀ r, g z = g s₀ * Complex.exp (H z) := by
  have hdiff : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ r) := by
    intro z hz
    exact ((hg z hz).deriv.differentiableAt.div (hg z hz).differentiableAt
      (hne z hz)).differentiableWithinAt
  obtain ⟨H, hH0, hH⟩ := hdiff.isExactOn_ball.with_val_at s₀ 0
  refine ⟨H, hH0, hH, ?_⟩
  set φ : ℂ → ℂ := fun z => g z * Complex.exp (-H z)
  have hφd : ∀ z ∈ ball s₀ r, HasDerivAt φ 0 z := by
    intro z hz
    have h1 := (hg z hz).differentiableAt.hasDerivAt
    have h2 := ((hH z hz).neg).cexp
    convert h1.mul h2 using 1
    field_simp [hne z hz]; ring
  have hconst : ∀ z ∈ ball s₀ r, φ z = φ s₀ := fun z hz =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun w hw => (hφd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hφd w hw).deriv) hz hs0
  intro z hz
  have := hconst z hz
  simp only [φ, hH0, neg_zero, Complex.exp_zero, mul_one] at this
  rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]


/-- Borel–Carathéodory mais Cauchy: cota da derivada de `H` com `Re H ≤ A`, `H s₀ = 0`. -/
theorem deriv_H {H : ℂ → ℂ} {s₀ z : ℂ} {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hH : DifferentiableOn ℂ H (ball s₀ (R / 2))) (hH0 : H s₀ = 0)
    (hre : ∀ w ∈ ball s₀ (R / 2), (H w).re ≤ A) (hz : ‖z - s₀‖ ≤ R / 4) :
    ‖deriv H z‖ ≤ 48 * A / R := by
  set K : ℂ → ℂ := fun w => H (s₀ + w)
  have hK : DifferentiableOn ℂ K (ball 0 (R / 2)) := by
    refine hH.comp (by fun_prop) fun w hw => ?_
    rw [mem_ball_zero_iff] at hw; rw [mem_ball, dist_eq_norm]; simpa using hw
  have hKre : Set.MapsTo K (ball 0 (R / 2)) {z | z.re ≤ A} := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    exact hre _ (by rw [mem_ball, dist_eq_norm]; simpa using hw)
  have hbd : ∀ w ∈ sphere z (R / 8), ‖H w‖ ≤ 6 * A := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have hw' : ‖w - s₀‖ ≤ 3 * R / 8 := by
      have := norm_sub_le (w - z) (s₀ - z)
      simp only [sub_sub_sub_cancel_right] at this
      rw [norm_sub_rev s₀ z] at this; linarith
    have hb := Complex.borelCaratheodory_zero hA hK hKre (by linarith)
      (by rw [mem_ball_zero_iff]; linarith : w - s₀ ∈ ball (0 : ℂ) (R / 2)) (by simp [K, hH0])
    simp only [K, add_sub_cancel] at hb
    refine hb.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (w - s₀)]
  have hdc : DiffContOnCl ℂ H (ball z (R / 8)) := by
    refine DifferentiableOn.diffContOnCl (hH.mono ?_)
    rw [closure_ball _ (by linarith)]
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]
    have := norm_sub_le (w - z) (s₀ - z)
    simp only [sub_sub_sub_cancel_right] at this
    rw [norm_sub_rev s₀ z] at this; linarith
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) hdc hbd
  calc ‖deriv H z‖ ≤ 6 * A / (R / 8) := this
    _ = 48 * A / R := by field_simp; ring

/-- **Lema de Landau** (forma de Titchmarsh 3.9, raios `R/2` e `R/4`) para `f` inteira:
se `‖f w‖ ≤ M ‖f s₀‖` na esfera de raio `R` com `M > 1`, então para `‖z − s₀‖ ≤ R/4` com
`f z ≠ 0`, `‖f′/f(z) − Σ_ρ d_ρ/(z − ρ)‖ ≤ 48 log M / R`, com `ρ` os zeros em `closedBall s₀ (R/2)`
e `d_ρ ≥ 1` as multiplicidades. -/
theorem landau {f : ℂ → ℂ} (hf : Differentiable ℂ f) {s₀ : ℂ} (hf0 : f s₀ ≠ 0) {R M : ℝ}
    (hR : 0 < R) (hM1 : 1 < M) (hM : ∀ w ∈ sphere s₀ R, ‖f w‖ ≤ M * ‖f s₀‖) :
    ∃ (S : Finset ℂ) (d : ℂ → ℕ),
      (∀ ρ ∈ S, ρ ∈ closedBall s₀ (R / 2) ∧ f ρ = 0 ∧ 1 ≤ d ρ) ∧
      (∀ ρ, ρ ∈ closedBall s₀ (R / 2) → f ρ = 0 → ρ ∈ S) ∧
      ∀ z, ‖z - s₀‖ ≤ R / 4 → f z ≠ 0 →
        ‖deriv f z / f z - ∑ ρ ∈ S, (d ρ : ℂ) / (z - ρ)‖ ≤ 48 * Real.log M / R := by
  obtain ⟨S, d, g, hg, hgne, hS, hSall, heq⟩ := fatora hf hf0 hR (R / 2)
  have hsub : ∀ z, z ∈ ball s₀ (R / 2) → z ∈ ball s₀ (2 * R) := fun z hz => by
    rw [mem_ball] at hz ⊢; linarith
  refine ⟨S, d, fun ρ hρ => hS ρ hρ, fun ρ hρ h0 => hSall ρ hρ (by
    rw [mem_closedBall] at hρ; rw [mem_ball]; linarith) h0, ?_⟩
  intro z hz hfz
  have hs0 : s₀ ∈ ball s₀ (R / 2) := mem_ball_self (by linarith)
  have hgR := razao_g hR hg hf0 (fun ρ hρ => (hS ρ hρ).1) heq hM
  obtain ⟨H, hH0, hHd, hHexp⟩ := log_holo (r := R / 2) (fun z hz => hg z (hsub z hz))
    (fun z hz => hgne z (hsub z hz) (ball_subset_closedBall hz)) hs0
  have hg0 : g s₀ ≠ 0 := hgne s₀ (hsub _ hs0) (mem_closedBall_self (by linarith))
  have hre : ∀ w ∈ ball s₀ (R / 2), (H w).re ≤ Real.log M := by
    intro w hw
    have h1 := hgR w (by rw [mem_ball] at hw; rw [mem_closedBall]; linarith)
    rw [hHexp w hw, norm_mul, Complex.norm_exp] at h1
    have hpos : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg0
    have h2 : Real.exp (H w).re ≤ M := by nlinarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr h2
  have hzb : z ∈ ball s₀ (R / 2) := by rw [mem_ball, dist_eq_norm]; linarith
  have hD := deriv_H hR (Real.log_pos hM1)
    (fun w hw => (hHd w hw).differentiableAt.differentiableWithinAt) hH0 hre hz
  rw [(hHd z hzb).deriv] at hD
  -- `f'/f = Σ d/(z-ρ) + g'/g`
  have hzB := hsub z hzb
  have hPz : (∏ ρ ∈ S, (z - ρ) ^ d ρ) ≠ 0 := by
    intro h; apply hfz; rw [heq z hzB, h, zero_mul]
  have hgz : g z ≠ 0 := by intro h; apply hfz; rw [heq z hzB, h, mul_zero]
  have hev : f =ᶠ[𝓝 z] fun w => (∏ ρ ∈ S, (w - ρ) ^ d ρ) * g w :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hzB) heq
  have hlog : deriv f z / f z =
      (∑ ρ ∈ S, (d ρ : ℂ) / (z - ρ)) + deriv g z / g z := by
    rw [hev.deriv_eq, heq z hzB]
    have hPd : DifferentiableAt ℂ (fun w => ∏ ρ ∈ S, (w - ρ) ^ d ρ) z := by fun_prop
    have := logDeriv_mul (f := fun w => ∏ ρ ∈ S, (w - ρ) ^ d ρ) (g := g) z hPz hgz hPd
      (hg z hzB).differentiableAt
    simp only [logDeriv_apply] at this
    rw [show (fun w => (∏ ρ ∈ S, (w - ρ) ^ d ρ) * g w) =
      (fun w => ∏ ρ ∈ S, (w - ρ) ^ d ρ) * g from rfl,
      show (∏ ρ ∈ S, (z - ρ) ^ d ρ) * g z = ((fun w => ∏ ρ ∈ S, (w - ρ) ^ d ρ) * g) z from rfl, this]
    congr 1
    have hfac : ∀ ρ ∈ S, (z - ρ) ≠ 0 := fun ρ hρ h => by
      apply hPz; exact Finset.prod_eq_zero hρ (by rw [h]; exact zero_pow (by have := (hS ρ hρ).2.2; omega))
    have := logDeriv_fun_prod (s := S) (f := fun ρ w => (w - ρ) ^ d ρ) (x := z)
      (fun ρ hρ => pow_ne_zero _ (hfac ρ hρ)) (fun ρ _ => by fun_prop)
    simp only [logDeriv_apply] at this
    rw [this]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have h1 := logDeriv_fun_pow (f := fun w => w - ρ) (x := z) (by fun_prop) (d ρ)
    simp only [logDeriv_apply] at h1
    rw [h1, deriv_sub_const, deriv_id'']
    ring
  rw [hlog, add_sub_cancel_left]
  exact hD

end ATK.DLVP
