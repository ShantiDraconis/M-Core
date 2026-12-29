import ClayBSDProof.RankDecomposition
import ATK.BaseRiemannXi
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.FieldTheory.Cardinality
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Complex Filter Topology Set
open scoped Real

namespace ATK.AnalyticOrderTransport48

/-- Recovered arithmetic producer from LigacaoBSDTestes: a local Euler factor is multiplicative. -/
theorem local_factor_multiplicative (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  have hc : (W.localPowerSeries R).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  unfold WeierstrassCurve.localEulerFactor
  by_cases hq : IsPrimePow (Nat.card (IsLocalRing.ResidueField R))
  · exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hq _ hc
  · have h0 : Nat.card (IsLocalRing.ResidueField R) = 0 := by
      by_contra hne
      have : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero hne
      have := Fintype.ofFinite (IsLocalRing.ResidueField R)
      exact hq (by rw [Nat.card_eq_fintype_card]; exact Fintype.isPrimePow_card_of_field)
    rw [h0]
    have h1 : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, hc]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

theorem elliptic_coeff_one (W : WeierstrassCurve ℚ) : W.LFunction 1 = 1 := by
  have key : W.LFunction.IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun _ => local_factor_multiplicative _ _
  exact key.map_one

/-- The original fixed BSD continuation has limit 1 towards positive real infinity.
The proof uses the actual arithmetic function, not an abstract scalar model. -/
theorem continuation_tendsto_one {E : WeierstrassCurve ℚ} {L : ℂ → ℂ}
    (hL : ClayBSD.IsContinuation E L) : Tendsto (fun x : ℝ => L x) atTop (𝓝 1) := by
  let a : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
  have hconv : LSeriesSummable a 2 := (hL.2 2 (by norm_num)).1
  have hab : LSeries.abscissaOfAbsConv a < ⊤ :=
    hconv.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have h := LSeries.tendsto_atTop hab
  have h1 : a 1 = 1 := by simp [a,elliptic_coeff_one]
  rw [h1] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (3/2 : ℝ)] with x hx
  exact ((hL.2 x (by simpa using hx)).2).symm

/-- The original BSD continuation has a finite analytic order at *every*
point, not merely at the centre, whenever the continuation exists. -/
theorem continuation_order_finite {E : WeierstrassCurve ℚ} {L : ℂ → ℂ}
    (hL : ClayBSD.IsContinuation E L) (z : ℂ) : analyticOrderAt L z ≠ ⊤ := by
  intro htop
  have hloc := analyticOrderAt_eq_top.mp htop
  have hA : AnalyticOnNhd ℂ L Set.univ := fun z _ => hL.1.analyticAt z
  have h0 : L = fun _ => 0 :=
    AnalyticOnNhd.eq_of_eventuallyEq hA (fun _ _ => analyticAt_const) hloc
  have h := continuation_tendsto_one hL
  rw [h0] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

theorem unit_factor_order {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (hg0 : g z ≠ 0) :
    analyticOrderAt (g * f) z = analyticOrderAt f z := by
  rw [analyticOrderAt_mul hg hf, hg.analyticOrderAt_eq_zero.mpr hg0, zero_add]

/-- A stronger transport: the first nonzero derivative is multiplied by
the value of the nonvanishing analytic factor at the centre. -/
theorem unit_factor_leading {f g : ℂ → ℂ} {z : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (ho : analyticOrderAt f z = m) :
    iteratedDeriv m (g * f) z = g z * iteratedDeriv m f z := by
  have hv := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp ho
  rw [iteratedDeriv_mul hg.contDiffAt hf.contDiffAt]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hne
    have hi_pos : 0 < i := Nat.pos_of_ne_zero hne
    have hm : m - i < m := by
      have hm' := Finset.mem_range.mp hi
      omega
    rw [hv.1 _ hm, mul_zero]
  · simp

theorem Gamma_pos_analytic {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Gamma z := by
  refine DifferentiableOn.analyticAt (s := {s:ℂ | 0 < s.re}) (fun w hw => ?_)
    ((isOpen_lt continuous_const continuous_re).mem_nhds hz)
  apply (differentiableAt_Gamma w ?_).differentiableWithinAt
  intro m h
  change 0 < w.re at hw
  have hr := congrArg Complex.re h
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  simp at hr
  linarith

theorem GammaR_pos_analytic {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Gammaℝ z := by
  have ha := differentiable_Gammaℝ_inv.analyticAt z
  have hb : (Gammaℝ z)⁻¹ ≠ 0 := inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz)
  have h := ha.inv hb
  change AnalyticAt ℂ (fun s => ((Gammaℝ s)⁻¹)⁻¹) z at h
  simpa only [inv_inv] using h

noncomputable def riemannFactor (s : ℂ) : ℂ := s*(s-1)/2*Gammaℝ s

theorem riemannFactor_analytic {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ riemannFactor z := by
  unfold riemannFactor
  have h : AnalyticAt ℂ (fun s : ℂ => s * (s-1) / 2) z := by fun_prop
  exact h.mul (GammaR_pos_analytic hz)

theorem riemannFactor_ne_zero {z : ℂ} (hz : 0 < z.re) (h1 : z ≠ 1) :
    riemannFactor z ≠ 0 := by
  have h0 : z ≠ 0 := by intro e; rw [e,zero_re] at hz; linarith
  exact mul_ne_zero (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) two_ne_zero)
    (Gammaℝ_ne_zero_of_re_pos hz)

theorem riemann_germ {z : ℂ} (hz : 0 < z.re) (h1 : z ≠ 1) :
    ATK.BaseRiemannXi.riemannXi =ᶠ[𝓝 z] riemannFactor * riemannZeta := by
  have hpos := (isOpen_lt continuous_const continuous_re).mem_nhds hz
  have hne := isOpen_compl_singleton.mem_nhds (show z ∈ ({1} : Set ℂ)ᶜ from h1)
  filter_upwards [hpos,hne] with w hw hw1
  have hw0 : w ≠ 0 := by
    intro e; change 0 < w.re at hw; rw [e,zero_re] at hw; linarith
  exact ATK.BaseRiemannXi.riemannXi_eq_zeta hw0 hw1 (Gammaℝ_ne_zero_of_re_pos hw)

theorem zeta_analytic_right {z : ℂ} (hz : z ≠ 1) : AnalyticAt ℂ riemannZeta z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ ({1}:Set ℂ)ᶜ from hz)] with w hw
  exact differentiableAt_riemannZeta hw

/-- Actual zeta and xi have the same multiplicities everywhere in the right half plane away from 1. -/
theorem riemann_order_transport {z : ℂ} (hz : 0 < z.re) (h1 : z ≠ 1) :
    analyticOrderAt ATK.BaseRiemannXi.riemannXi z = analyticOrderAt riemannZeta z := by
  rw [analyticOrderAt_congr (riemann_germ hz h1)]
  exact unit_factor_order (zeta_analytic_right h1) (riemannFactor_analytic hz) (riemannFactor_ne_zero hz h1)

theorem riemann_leading_transport {z : ℂ} {m : ℕ} (hz : 0 < z.re) (h1 : z ≠ 1)
    (ho : analyticOrderAt riemannZeta z = m) :
    iteratedDeriv m ATK.BaseRiemannXi.riemannXi z =
       riemannFactor z * iteratedDeriv m riemannZeta z := by
  rw [(riemann_germ hz h1).iteratedDeriv_eq m]
  exact unit_factor_leading (zeta_analytic_right h1) (riemannFactor_analytic hz) ho

/-- Actual weight-two completion multiplier N^(s/2)(2π)^(-s)Γ(s), expressed through exp/log.
N is a positive conductor parameter, not claimed to be a certified conductor here. -/
noncomputable def bsdFactor (N : ℕ) (s : ℂ) : ℂ :=
  Complex.exp ((s/2) * Complex.log (N:ℂ) - s * Complex.log (2*π)) * Gamma s

theorem bsdFactor_analytic (N : ℕ) : AnalyticAt ℂ (bsdFactor N) 1 := by
  unfold bsdFactor
  apply AnalyticAt.mul _ (Gamma_pos_analytic (by norm_num))
  fun_prop

theorem bsdFactor_ne_zero (N : ℕ) : bsdFactor N 1 ≠ 0 := by
  unfold bsdFactor
  exact mul_ne_zero (Complex.exp_ne_zero _) (by rw [Gamma_one]; exact one_ne_zero)

theorem bsd_order_transport {E : WeierstrassCurve ℚ} {L : ℂ → ℂ}
    (hL : ClayBSD.IsContinuation E L) (N : ℕ) :
    analyticOrderAt (bsdFactor N * L) 1 = analyticOrderAt L 1 :=
  unit_factor_order (hL.1.analyticAt 1) (bsdFactor_analytic N) (bsdFactor_ne_zero N)

theorem bsd_leading_transport {E : WeierstrassCurve ℚ} {L : ℂ → ℂ} {m : ℕ}
    (hL : ClayBSD.IsContinuation E L) (N : ℕ) (ho : analyticOrderAt L 1 = m) :
    iteratedDeriv m (bsdFactor N * L) 1 = bsdFactor N 1 * iteratedDeriv m L 1 :=
  unit_factor_leading (hL.1.analyticAt 1) (bsdFactor_analytic N) ho

/-- Replay the original RankOpen consumer using the completed-function order
rather than a new or independently chosen order parameter. -/
theorem rank_open_completed_replay (h : ClayBSDProof.RankDecomposition.RankOpen)
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {L : ℂ → ℂ}
    (hL : ClayBSD.IsContinuation E L) (N : ℕ)
    (h2 : 2 ≤ analyticOrderAt (bsdFactor N * L) 1) :
    (analyticOrderAt (bsdFactor N * L) 1 : Cardinal) = ClayBSD.algebraicRank E := by
  rw [bsd_order_transport hL N] at h2 ⊢
  exact h E L hL h2

theorem low_rank_completed_replay (h : ClayBSDProof.RankDecomposition.LowRankTheorem)
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {L : ℂ → ℂ}
    (hL : ClayBSD.IsContinuation E L) (N : ℕ)
    (h1 : analyticOrderAt (bsdFactor N * L) 1 ≤ 1) :
    (analyticOrderAt (bsdFactor N * L) 1 : Cardinal) = ClayBSD.algebraicRank E := by
  rw [bsd_order_transport hL N] at h1 ⊢
  exact h E L hL h1


theorem bsd_center_factor (N : ℕ) (hN : 0 < N) :
    bsdFactor N 1 = ((Real.sqrt N / (2 * Real.pi) : ℝ) : ℂ) := by
  unfold bsdFactor
  rw [Gamma_one,mul_one,one_mul,Complex.exp_sub,
    Complex.exp_log (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero : (Real.pi : ℂ) ≠ 0))]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he : Complex.exp ((1 / 2 : ℂ) * Complex.log (N:ℂ)) =
      ((Real.sqrt N : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hN',Complex.ofReal_exp,Complex.ofReal_mul,
      Complex.natCast_log, Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring_nf
  rw [he]
  push_cast
  rfl

theorem bsd_leading_exact_constant {E : WeierstrassCurve ℚ} {L : ℂ → ℂ} {m : ℕ}
    (hL : ClayBSD.IsContinuation E L) (N : ℕ) (hN : 0 < N)
    (ho : analyticOrderAt L 1 = m) :
    iteratedDeriv m (bsdFactor N * L) 1 =
      ((Real.sqrt N / (2 * Real.pi) : ℝ) : ℂ) * iteratedDeriv m L 1 := by
  rw [bsd_leading_transport hL N ho,bsd_center_factor N hN]

theorem xi_order_finite (z : ℂ) : analyticOrderAt ATK.BaseRiemannXi.riemannXi z ≠ ⊤ := by
  intro ht
  have hz := analyticOrderAt_eq_top.mp ht
  have ha : AnalyticOnNhd ℂ ATK.BaseRiemannXi.riemannXi Set.univ :=
    fun u _ => ATK.BaseRiemannXi.differentiable_riemannXi.analyticAt u
  have h0 : ATK.BaseRiemannXi.riemannXi = fun _ => 0 :=
    AnalyticOnNhd.eq_of_eventuallyEq ha (fun _ _ => analyticAt_const) hz
  have h := congrFun h0 0
  rw [ATK.BaseRiemannXi.riemannXi_zero] at h
  norm_num at h

/-- Functional symmetry of genuine xi preserves analytic multiplicity. -/
theorem xi_reflection_order (z : ℂ) :
    analyticOrderAt ATK.BaseRiemannXi.riemannXi (1-z) =
      analyticOrderAt ATK.BaseRiemannXi.riemannXi z := by
  let g : ℂ → ℂ := fun s => 1-s
  have hg : AnalyticAt ℂ g z := by dsimp [g]; fun_prop
  have hd : deriv g z ≠ 0 := by
    dsimp [g]
    rw [deriv_const_sub]
    simp
  have he : ATK.BaseRiemannXi.riemannXi ∘ g = ATK.BaseRiemannXi.riemannXi :=
    funext ATK.BaseRiemannXi.riemannXi_one_sub
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := ATK.BaseRiemannXi.riemannXi) hg hd
  rw [he] at h
  exact h.symm

/-- Opposite real coordinates of genuine zeta have identical multiplicity
in the critical strip; this does not put their real parts on 1/2. -/
theorem zeta_reflection_order {z : ℂ} (hz : 0 < z.re) (hl : z.re < 1) :
    analyticOrderAt riemannZeta (1-z) = analyticOrderAt riemannZeta z := by
  have hz1 : z ≠ 1 := by intro h; rw [h,one_re] at hl; linarith
  have hR : 0 < (1-z).re := by simp; linarith
  have hR1 : 1-z ≠ 1 := by intro h; have hr := congrArg Complex.re h; simp at hr; linarith
  rw [← riemann_order_transport hR hR1,← riemann_order_transport hz hz1]
  exact xi_reflection_order z


/-- The original RH consumer is replayed from zero analytic order at
all off-line points of the critical strip. -/
theorem riemann_offline_order_iff :
    RiemannHypothesis ↔
      ∀ z : ℂ, 0 < z.re → z.re < 1 → z.re ≠ 1/2 → analyticOrderAt riemannZeta z = 0 := by
  rw [ATK.BaseRiemannXi.riemannHypothesis_iff_xi]
  constructor
  · intro h z hz hl hne
    have h1 : z ≠ 1 := by intro e; rw [e,one_re] at hl; linarith
    rw [← riemann_order_transport hz h1,
      (ATK.BaseRiemannXi.differentiable_riemannXi.analyticAt z).analyticOrderAt_eq_zero]
    exact fun hz0 => hne (h z hz0)
  · intro h z hz0
    obtain ⟨hz,hl⟩ := ATK.BaseRiemannXi.riemannXi_zero_mem_strip hz0
    by_contra hne
    have h1 : z ≠ 1 := by intro e; rw [e,one_re] at hl; linarith
    have ho := h z hz hl hne
    rw [← riemann_order_transport hz h1,
      (ATK.BaseRiemannXi.differentiable_riemannXi.analyticAt z).analyticOrderAt_eq_zero] at ho
    exact ho hz0

def CompletedRankOpen : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ), ClayBSD.IsContinuation E L →
    ∀ N : ℕ, 0 < N → 2 ≤ analyticOrderAt (bsdFactor N * L) 1 →
      (analyticOrderAt (bsdFactor N * L) 1 : Cardinal) = ClayBSD.algebraicRank E

theorem original_rank_open_iff_completed :
    ClayBSDProof.RankDecomposition.RankOpen ↔ CompletedRankOpen := by
  constructor
  · intro h E inst L hL N hN h2
    exact rank_open_completed_replay h hL N h2
  · intro h E inst L hL h2
    have h2' : 2 ≤ analyticOrderAt (bsdFactor 1 * L) 1 := by
      rw [bsd_order_transport hL 1]; exact h2
    have hh := h E L hL 1 (by decide) h2'
    rwa [bsd_order_transport hL 1] at hh

/-- Exact original consumer, with the residual rank condition transported
to the completed L-function. Neither published bridge is posited as proved. -/
theorem original_bsd_completed_frontier
    (hc : ClayBSDProof.RankDecomposition.ContinuationExists)
    (hl : ClayBSDProof.RankDecomposition.LowRankTheorem) :
    ClayBSD.Conjecture ↔ CompletedRankOpen :=
  (ClayBSDProof.RankDecomposition.conjecture_iff_rankOpen hc hl).trans
    original_rank_open_iff_completed

end ATK.AnalyticOrderTransport48

#print axioms ATK.AnalyticOrderTransport48.local_factor_multiplicative
#print axioms ATK.AnalyticOrderTransport48.elliptic_coeff_one
#print axioms ATK.AnalyticOrderTransport48.continuation_tendsto_one
#print axioms ATK.AnalyticOrderTransport48.continuation_order_finite
#print axioms ATK.AnalyticOrderTransport48.unit_factor_order
#print axioms ATK.AnalyticOrderTransport48.unit_factor_leading
#print axioms ATK.AnalyticOrderTransport48.Gamma_pos_analytic
#print axioms ATK.AnalyticOrderTransport48.GammaR_pos_analytic
#print axioms ATK.AnalyticOrderTransport48.riemannFactor_analytic
#print axioms ATK.AnalyticOrderTransport48.riemannFactor_ne_zero
#print axioms ATK.AnalyticOrderTransport48.riemann_germ
#print axioms ATK.AnalyticOrderTransport48.zeta_analytic_right
#print axioms ATK.AnalyticOrderTransport48.riemann_order_transport
#print axioms ATK.AnalyticOrderTransport48.riemann_leading_transport
#print axioms ATK.AnalyticOrderTransport48.bsdFactor_analytic
#print axioms ATK.AnalyticOrderTransport48.bsdFactor_ne_zero
#print axioms ATK.AnalyticOrderTransport48.bsd_order_transport
#print axioms ATK.AnalyticOrderTransport48.bsd_leading_transport
#print axioms ATK.AnalyticOrderTransport48.rank_open_completed_replay
#print axioms ATK.AnalyticOrderTransport48.low_rank_completed_replay

#print axioms ATK.AnalyticOrderTransport48.bsd_center_factor
#print axioms ATK.AnalyticOrderTransport48.bsd_leading_exact_constant
#print axioms ATK.AnalyticOrderTransport48.xi_order_finite
#print axioms ATK.AnalyticOrderTransport48.xi_reflection_order
#print axioms ATK.AnalyticOrderTransport48.zeta_reflection_order

#print axioms ATK.AnalyticOrderTransport48.riemann_offline_order_iff
#print axioms ATK.AnalyticOrderTransport48.original_rank_open_iff_completed
#print axioms ATK.AnalyticOrderTransport48.original_bsd_completed_frontier
#print axioms ClayBSDProof.RankDecomposition.conjecture_iff_rankOpen
#print axioms ClayBSD.continuation_unique
