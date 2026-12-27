import ATK.BaseRiemannXi
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Repair of LogDerivPositivity (refuted for uncompleted zeta): use the genuine
completed entire ξ and a finite lower bound on its logarithmic derivative.
The bound itself remains to be proved; no Riemann Hypothesis is assumed.
The local proof is adapted from historical RiemannLogDerivative.lean.
-/
namespace ATK.RiemannLogDerivativeRepair
open Complex Filter Topology Set ATK.BaseRiemannXi
theorem logDerivative_near_zero_below {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hz₀ : f z₀ = 0) (hord : analyticOrderAt f z₀ ≠ ⊤) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      (deriv f (z₀ - (ε : ℂ)) / f (z₀ - (ε : ℂ))).re < M := by
  classical
  -- A fatoração local `f = (· - z₀) ^ m • g` com `g z₀ ≠ 0`.
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_ne_top.mp hord
  set m := analyticOrderNatAt f z₀ with hm_def
  have hcast : (m : ℕ∞) = analyticOrderAt f z₀ := Nat.cast_analyticOrderNatAt hord
  have hm0 : analyticOrderAt f z₀ ≠ 0 := hf.analyticOrderAt_ne_zero.mpr hz₀
  have hmne : m ≠ 0 := by intro h0; apply hm0; rw [← hcast, h0]; simp
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 :=
    ⟨m - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hmne)).symm⟩
  rw [hk] at hfg
  -- Reescrevemos `•` como `*` em `ℂ`.
  have hfg' : f =ᶠ[𝓝 z₀] fun z => (z - z₀) ^ (k + 1) * g z := by
    filter_upwards [hfg] with z hz using by rw [hz]; simp [smul_eq_mul]
  -- `g'/g`, cuja parte real é continua em `z₀`.
  have hgderiv : AnalyticAt ℂ (deriv g) z₀ := hg.deriv
  have hφcont : ContinuousAt (fun z => deriv g z / g z) z₀ :=
    ContinuousAt.div₀ hgderiv.continuousAt hg.continuousAt hg0
  have hboundEv : ∀ᶠ z in 𝓝 z₀, (deriv g z / g z).re < (deriv g z₀ / g z₀).re + 1 := by
    have hre : ContinuousAt (fun z => (deriv g z / g z).re) z₀ :=
      Complex.continuous_re.continuousAt.comp hφcont
    exact hre.tendsto.eventually_lt_const (by linarith)
  have hgnz : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hganalytic : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ g z := hg.eventually_analyticAt
  -- Tudo junto, numa única vizinhança aberta `U` de `z₀`.
  have hev : ∀ᶠ z in 𝓝 z₀,
      (f z = (z - z₀) ^ (k + 1) * g z) ∧ g z ≠ 0 ∧ AnalyticAt ℂ g z ∧
        (deriv g z / g z).re < (deriv g z₀ / g z₀).re + 1 :=
    hfg'.and (hgnz.and (hganalytic.and hboundEv))
  obtain ⟨U, hU, hUopen, hUmem⟩ := eventually_nhds_iff.mp hev
  -- A identidade algébrica, válida em todo `x ∈ U` com `x ≠ z₀`.
  have hidentity : ∀ x ∈ U, x ≠ z₀ →
      deriv f x / f x = (↑(k + 1) : ℂ) / (x - z₀) + deriv g x / g x := by
    intro x hx hxz
    obtain ⟨hfx, hgx, hgx_an, _⟩ := hU x hx
    have hw : x - z₀ ≠ 0 := sub_ne_zero.mpr hxz
    have heqU : f =ᶠ[𝓝 x] fun z => (z - z₀) ^ (k + 1) * g z :=
      Filter.eventuallyEq_of_mem (hUopen.mem_nhds hx) (fun y hy => (hU y hy).1)
    have hu' : HasDerivAt (fun z : ℂ => (z - z₀) ^ (k + 1)) ((↑(k + 1) : ℂ) * (x - z₀) ^ k) x := by
      have h1 : HasDerivAt (fun z : ℂ => z - z₀) 1 x := (hasDerivAt_id x).sub_const z₀
      have h2 := h1.fun_pow (k + 1)
      simpa using h2
    have hv' : HasDerivAt g (deriv g x) x := hgx_an.differentiableAt.hasDerivAt
    have hmul := hu'.mul hv'
    have hfderiv : HasDerivAt f
        ((↑(k + 1) : ℂ) * (x - z₀) ^ k * g x + (x - z₀) ^ (k + 1) * deriv g x) x :=
      hmul.congr_of_eventuallyEq heqU
    have hwk : (x - z₀) ^ (k + 1) ≠ 0 := pow_ne_zero _ hw
    rw [hfderiv.deriv, hfx]
    field_simp [hw, hgx, hwk]
    ring
  -- Existe `δ₁ > 0` tal que `z₀ - ε ∈ U` para `0 < ε < δ₁`.
  have hVopen : IsOpen ((fun ε : ℝ => z₀ - (ε : ℂ)) ⁻¹' U) :=
    (continuous_const.sub Complex.continuous_ofReal).isOpen_preimage U hUopen
  have hVmem : (0 : ℝ) ∈ (fun ε : ℝ => z₀ - (ε : ℂ)) ⁻¹' U := by simpa using hUmem
  have hVnhds : ((fun ε : ℝ => z₀ - (ε : ℂ)) ⁻¹' U) ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (hVopen.mem_nhds hVmem)
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hVnhds
  have hδ₁pos' : (0:ℝ) < δ₁ := hδ₁pos
  -- O limiar a partir do crescimento do termo polar.
  set C : ℝ := |(deriv g z₀ / g z₀).re| + |M| + 1 with hC_def
  have hC_pos : 0 < C := by positivity
  have hk1pos : (0:ℝ) < (↑(k + 1) : ℝ) := by positivity
  set δ₃ : ℝ := (↑(k + 1) : ℝ) / C with hδ₃_def
  have hδ₃pos : 0 < δ₃ := div_pos hk1pos hC_pos
  refine ⟨min δ₁ δ₃, lt_min hδ₁pos' hδ₃pos, fun ε hε0 hεδ => ?_⟩
  have hε1 : ε < δ₁ := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hε3 : ε < δ₃ := lt_of_lt_of_le hεδ (min_le_right _ _)
  have hxU : z₀ - (ε : ℂ) ∈ U := hδ₁ ⟨hε0, hε1⟩
  have hxz : z₀ - (ε : ℂ) ≠ z₀ := by
    intro h
    have hε0' : (ε : ℂ) = 0 := by linear_combination -h
    have : ε = 0 := by exact_mod_cast hε0'
    exact absurd this hε0.ne'
  have hbound : (deriv g (z₀ - (ε : ℂ)) / g (z₀ - (ε : ℂ))).re < C + M := by
    obtain ⟨_, _, _, hb⟩ := hU (z₀ - (ε : ℂ)) hxU
    have hle := le_abs_self (deriv g z₀ / g z₀).re
    linarith [neg_abs_le M]
  have hid := hidentity (z₀ - (ε : ℂ)) hxU hxz
  have hsub : (z₀ - (ε : ℂ)) - z₀ = -(ε : ℂ) := by ring
  have hre1 : ((↑(k + 1) : ℂ) / (-(ε : ℂ))).re = -((↑(k + 1) : ℝ) / ε) := by
    have heq : (↑(k + 1) : ℂ) / (-(ε : ℂ)) = ((-((↑(k + 1) : ℝ) / ε) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, Complex.ofReal_re]
  have hCε : C < (↑(k + 1) : ℝ) / ε := by
    rw [hδ₃_def] at hε3
    have hstep : ε * C < (↑(k + 1) : ℝ) := (lt_div_iff₀ hC_pos).mp hε3
    rw [lt_div_iff₀ hε0]
    linarith [mul_comm C ε]
  rw [hid, hsub, Complex.add_re, hre1]
  have hXY : (deriv g (z₀ - (ε : ℂ)) / g (z₀ - (ε : ℂ))).re < (↑(k + 1) : ℝ) / ε + M := by linarith
  linarith [hXY]

theorem xi_analyticOrder_ne_top (z : ℂ) : analyticOrderAt riemannXi z ≠ ⊤ := by
  have ha : AnalyticOnNhd ℂ riemannXi Set.univ :=
    fun w _ => differentiable_riemannXi.analyticAt w
  have h0 : riemannXi 0 ≠ 0 := by rw [riemannXi_zero]; norm_num
  have ho : analyticOrderAt riemannXi 0 ≠ ⊤ := by
    rw [(ha 0 (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr h0]
    exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected ha isPreconnected_univ
    (Set.mem_univ 0) (Set.mem_univ z) ho

/-- On the right of the critical line it suffices to prove any finite
lower bound, not the false positive-sign claim for bare ζ. -/
def CompletedLowerBound : Prop :=
  ∃ M : ℝ, ∀ s : ℂ, 1/2 < s.re → riemannXi s ≠ 0 →
    M ≤ (deriv riemannXi s / riemannXi s).re

theorem completed_lower_bound_implies_RH (h : CompletedLowerBound) :
    RiemannHypothesis := by
  obtain ⟨M,hM⟩ := h
  rw [riemannHypothesis_iff_xi]
  intro s hs
  by_contra hne
  obtain ⟨z,hz,hzr⟩ : ∃ z : ℂ, riemannXi z = 0 ∧ 1/2 < z.re := by
    rcases lt_or_gt_of_ne hne with hl | hr
    · refine ⟨1-s,by rw [riemannXi_one_sub]; exact hs,?_⟩
      simp only [sub_re,one_re]
      linarith
    · exact ⟨s,hs,hr⟩
  obtain ⟨δ,hδ,hb⟩ := logDerivative_near_zero_below
    (differentiable_riemannXi.analyticAt z) hz (xi_analyticOrder_ne_top z) (min M 0)
  let ε := min (δ/2) ((z.re - 1/2)/2)
  have he : 0 < ε := lt_min (by linarith) (by linarith)
  have hed : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have heg : ε < z.re - 1/2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hr : 1/2 < (z - (ε:ℂ)).re := by simp; linarith
  have hn := hb ε he hed
  have hnon : riemannXi (z-(ε:ℂ)) ≠ 0 := by
    intro hzero
    rw [hzero,div_zero,zero_re] at hn
    exact (not_lt_of_ge (min_le_right M 0)) hn
  exact (not_lt_of_ge (hM _ hr hnon)) (lt_of_lt_of_le hn (min_le_left _ _))

#print axioms logDerivative_near_zero_below
#print axioms xi_analyticOrder_ne_top
#print axioms completed_lower_bound_implies_RH
end ATK.RiemannLogDerivativeRepair

