import ATK.ProducerPropagation

namespace ATK.ProducerExactness

open ATK.Conditional.Hodge in
theorem hodge_exact (M : HodgeModel) :
    HodgeConjectureQ M ↔ KnownCases M ∧ MiddleCodimensionQ M := by
  constructor
  · intro h
    have hc := (hodgeClassical_iff M).mp h
    exact ⟨fun X hX p a _ ha => hc X hX p a ha,
      (middleClassical_iff M).mpr (fun X hX p a _ _ ha => hc X hX p a ha)⟩
  · intro h
    exact hodge_conditional h.1 h.2

open ATK.Conditional.BSD in
theorem bsd_exact (M : BSDModel) :
    BSDFull M ↔ GrossZagierKolyvagin M ∧ RankOpenQ M ∧ RefinedOpen M := by
  constructor
  · intro h
    have hc := (bsdRank_iff_eq M).mp h.1
    exact ⟨fun E _ => (hc E).symm,
      (rankOpen_iff_eq M).mpr (fun E _ => (hc E).symm), h.2⟩
  · intro h
    exact bsd_conditional h.1 h.2.1 h.2.2

open ATK.Conditional.PvsNP in
theorem pnp_equal_exact {M : ComplexityModel} {SAT : M.Lang}
    (h : CookLevin M SAT) : M.P = M.NP ↔ SAT ∈ M.P := by
  constructor
  · intro he
    rw [he]
    exact h.1
  · intro hs
    apply Set.Subset.antisymm M.P_subset_NP
    intro L hL
    exact M.P_closed_under_red (h.2 L hL) hs

open ATK.Conditional.PvsNP in
theorem pnp_separate_exact :
    PneNPQ ATK.ModeloPNP.modeloPNP ↔
      SATNotInP ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT :=
  pneNP_iff_sat_not_in_P ATK.ObligationsClosed.B4

open ATK.Conditional.Riemann Filter Topology in
theorem rh_weak_route (h : Tendsto DN atTop (𝓝 0)) :
    RiemannHypothesis :=
  ATK.ObligationsClosed.B1 h

open ATK.Conditional.NavierStokes in
theorem ns_obstruction
    (h : ¬ ClayStatementA ATK.LigacaoNS.modeloNS) :
    ¬ EnstrophyAPrioriBoundQ ATK.LigacaoNS.modeloNS :=
  fun b => h (ATK.ProducerPropagation.ns_concrete b)

end ATK.ProducerExactness

#print axioms ATK.ProducerExactness.hodge_exact
#print axioms ATK.ProducerExactness.bsd_exact
#print axioms ATK.ProducerExactness.pnp_equal_exact
#print axioms ATK.ProducerExactness.pnp_separate_exact
#print axioms ATK.ProducerExactness.rh_weak_route
#print axioms ATK.ProducerExactness.ns_obstruction
