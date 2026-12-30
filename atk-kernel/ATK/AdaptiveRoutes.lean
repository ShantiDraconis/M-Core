import ATK.AdaptiveCore
import ATK.EnunciadosOficiais
import ATK.NecessidadeRH
import ATK.BealFermatDescent
import ATK.BSDPortoes
import ATK.FinalRoot

/-!
Seven independent lanes. These are sufficient reductions, not unconditional
solutions. Model-relative lanes retain their fidelity obligations.
-/
namespace ATK.AdaptiveRoutes
open ATK.AdaptiveCore
open ATK.EnunciadosOficiais
open ATK.Conditional.Riemann
open Filter Topology Set

-- RH: no prescribed convergence rate.
def ArbitraryAccuracy : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, DN N < ε

theorem rh_of_accuracy (h : ArbitraryAccuracy) : RiemannHypothesis := by
  have hb : BddBelow (Set.range DN) :=
    ⟨0, by rintro x ⟨n,rfl⟩; exact DN_nonneg n⟩
  apply ATK.BaezDuarteBridge.riemann_of_iInf_zero
  apply le_antisymm
  · by_contra hn
    have hp : 0 < (⨅ n, DN n) := lt_of_not_ge hn
    obtain ⟨n,hn⟩ := h _ hp
    exact (not_lt_of_ge (ciInf_le hb n)) hn
  · exact le_ciInf DN_nonneg

def rhAccuracy : Route RiemannHypothesis :=
  ⟨"arbitrary accuracy", ArbitraryAccuracy, rh_of_accuracy⟩

def rhLimit : Route RiemannHypothesis :=
  ⟨"DN tends to zero", Tendsto DN atTop (𝓝 0),
    ATK.NecessidadeRH.rh_iff_DN.mpr⟩

def rhRoutes : Route RiemannHypothesis :=
  either _ rhAccuracy rhLimit "accuracy or limit"

-- Beal: exact pairwise-coprime descent route, plus a local modular exclusion.
def bealDescent : Route ATK.Conditional.Beal.BealConjectureQ :=
  ⟨"pairwise coprime residual descent", ATK.BealFermatDescent.ExclusaoResidualDescidaPairwise,
    ATK.BealFermatDescent.beal_iff_residual_descida_pairwise.mpr⟩

theorem odd_odd_even_square_exclusion (a b c : ℤ) :
    (2*a+1)^2 + (2*b+1)^2 ≠ (2*c)^2 := by
  intro h
  have he : 4*(a*a+a+b*b+b)+2 = 4*(c*c) := by nlinarith [h]
  omega

-- NS: two overlapping time budgets, independently obtained, suffice.
open ATK.Conditional.NavierStokes in
theorem ns_split_bound (M : NSModel)
    (h : ∀ u, M.Admissible u → ∀ T : ℝ, 0 < T → M.SmoothOn u T →
      ∃ B C : ℝ,
        (∀ t ∈ Set.Ico 0 T, t ≤ T/2 → M.enstrophy u t ≤ B) ∧
        (∀ t ∈ Set.Ico 0 T, T/2 ≤ t → M.enstrophy u t ≤ C)) :
    EnstrophyAPrioriBoundQ M := by
  refine (EnstrophyAPrioriBound_iff_real M).mpr ?_
  intro u hu T hT hS
  obtain ⟨B,C,hB,hC⟩ := h u hu T hT hS
  refine ⟨max B C, ?_⟩
  intro t ht
  rcases le_total t (T/2) with hleft | hright
  · exact (hB t ht hleft).trans (le_max_left B C)
  · exact (hC t ht hright).trans (le_max_right B C)

def nsEnstrophy : Route NS :=
  ⟨"genuine NS enstrophy",
    ATK.Conditional.NavierStokes.EnstrophyBlowupCriterionQ ATK.LigacaoNS.modeloNS ∧
    ATK.Conditional.NavierStokes.EnstrophyAPrioriBoundQ ATK.LigacaoNS.modeloNS,
    fun h => ns_iff_clay.mpr (ATK.Conditional.NavierStokes.ns_conditional h.1 h.2)⟩

-- P versus NP: arbitrary separating language, no requirement to use SAT.
open ATK.Conditional.PvsNP in
theorem pnp_separating_language (M : ComplexityModel)
    (h : ∃ L : M.Lang, L ∈ M.NP ∧ L ∉ M.P) : PneNPQ M := by
  obtain ⟨L,hNP,hnot⟩ := h
  intro heq
  apply hnot
  rw [heq]
  exact hNP

def pnpWitness : Route PNP :=
  ⟨"separating language",
    ∃ L : ATK.ModeloPNP.modeloPNP.Lang,
      L ∈ ATK.ModeloPNP.modeloPNP.NP ∧ L ∉ ATK.ModeloPNP.modeloPNP.P,
    fun h => pnp_iff_modelo.mpr (pnp_separating_language _ h)⟩

-- Hodge: a genuine spanning family of algebraic classes is sufficient.
theorem hodge_span_transfer (V : Type) [AddCommGroup V] [Module ℚ V]
    (H A : Submodule ℚ V) (S : Set V)
    (hgen : H ≤ Submodule.span ℚ S) (halg : S ⊆ A) : H ≤ A :=
  hgen.trans (Submodule.span_le.mpr halg)

def hodgeMiddle (C : ATK.HodgeOficial.ConstrucoesHodge) : Route (Hodge C) :=
  ⟨"known cases and middle codimension",
    ATK.Conditional.Hodge.KnownCases (ATK.HodgeOficial.modelo C) ∧
    ATK.Conditional.Hodge.MiddleCodimensionQ (ATK.HodgeOficial.modelo C),
    fun h => (hodge_iff_modelo C).mpr (ATK.Conditional.Hodge.hodge_conditional h.1 h.2)⟩

-- BSD: rank can close separately from the stronger refined statement.
open ATK.Conditional.BSD in
theorem bsd_rank_two_bounds (M : BSDModel)
    (h1 : ∀ E, M.rank E ≤ M.analyticRank E)
    (h2 : ∀ E, M.analyticRank E ≤ M.rank E) : BSDRankQ M :=
  (bsdRank_iff_eq M).mpr fun E => le_antisymm (h2 E) (h1 E)

open ATK.Conditional.BSD in
def bsdRankBounds (M : BSDModel) : Route (BSDRankQ M) :=
  ⟨"two rank inequalities", (∀ E, M.rank E ≤ M.analyticRank E) ∧
    (∀ E, M.analyticRank E ≤ M.rank E),
    fun h => bsd_rank_two_bounds M h.1 h.2⟩

open ATK.Conditional.BSD in
def bsdFullParts (M : BSDModel) : Route (BSDFull M) :=
  ⟨"rank and refined formula", BSDRankQ M ∧ RefinedOpen M,
    fun h => ⟨h.1,h.2⟩⟩

-- Yang-Mills: positive lower gap bounds can be weakened, not fabricated.
open ATK.YMOficial in
theorem spectral_region_antitone (d D : ℝ) (hd : 0 ≤ d) (h : d ≤ D) :
    regiaoGap D ⊆ regiaoGap d := by
  intro p hp
  have hsq : d^2 ≤ D^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hd (hd.trans h))]
  rcases hp with hp | hp
  · exact Or.inl hp
  · exact Or.inr ⟨hp.1, hsq.trans hp.2⟩

open ATK.YMOficial ATK.L5Base in
theorem ym_gap_weaken (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (W : Wightman H)
    (d D : ℝ) (hd : 0 ≤ d) (h : d ≤ D) (hg : GapMassa W D) :
    GapMassa W d := by
  intro ψ χ g hdis
  apply hg ψ χ g
  exact Set.disjoint_left.mpr (fun p hp hq =>
    Set.disjoint_left.mp hdis hp (spectral_region_antitone d D hd h hq))

-- The direct routes accept any actual proof of the exact declared target.
-- Hodge and YM still require genuine constructions / correspondence.
def directSeven (C : ATK.HodgeOficial.ConstrucoesHodge) (Corr : Correspondencia) :
    Route (Sete C Corr) := direct (Sete C Corr)

theorem assemble_independent (C : ATK.HodgeOficial.ConstrucoesHodge)
    (Corr : Correspondencia) (r1 : Route RH) (r2 : Route Beal)
    (r3 : Route NS) (r4 : Route PNP) (r5 : Route BSD)
    (r6 : Route (Hodge C)) (r7 : Route (YM Corr))
    (h1 : r1.premise) (h2 : r2.premise) (h3 : r3.premise)
    (h4 : r4.premise) (h5 : r5.premise) (h6 : r6.premise) (h7 : r7.premise) :
    Sete C Corr :=
  ⟨r1.transfer h1,r2.transfer h2,r3.transfer h3,r4.transfer h4,
    r5.transfer h5,r6.transfer h6,r7.transfer h7⟩

end ATK.AdaptiveRoutes

#print axioms ATK.AdaptiveRoutes.rh_of_accuracy
#print axioms ATK.AdaptiveRoutes.odd_odd_even_square_exclusion
#print axioms ATK.AdaptiveRoutes.ns_split_bound
#print axioms ATK.AdaptiveRoutes.pnp_separating_language
#print axioms ATK.AdaptiveRoutes.hodge_span_transfer
#print axioms ATK.AdaptiveRoutes.bsd_rank_two_bounds
#print axioms ATK.AdaptiveRoutes.spectral_region_antitone
#print axioms ATK.AdaptiveRoutes.ym_gap_weaken
#print axioms ATK.AdaptiveRoutes.assemble_independent
