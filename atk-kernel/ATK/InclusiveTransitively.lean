import ATK.InclusiveClassical
import ATK.Obstrucoes
import ATK.ObstrucoesNSYM
import ATK.ResiduoYM
import ATK.Coexistence
import Mathlib.Data.Set.Card
namespace ATK.Obstrucoes
open ATK.ClosedMathReal ATK.Termos

theorem beal_cardinality_exact :
    ATK.OrientedZero.QualifiedZero .diofantine bealResidual ↔ ∀ a b c x y z, ¬ ObstrucaoBeal a b c x y z :=
  bealResidual_iff.trans (Beal.exato.trans beal_iff_sem_obstrucao)

theorem hodge_middle_cardinality_exact (H : ATK.Conditional.Hodge.HodgeModel.{0,0}) :
    ATK.OrientedZero.QualifiedZero .algebraicCycle (hodgeResidual H) ↔ ¬ ObstrucaoHodgeMeio H := by
  rw [hodgeResidual_iff]
  change ATK.Conditional.Hodge.MiddleCodimension H ↔ ¬ ObstrucaoHodgeMeio H
  constructor
  · rintro h ⟨X,hs,p,a,hl,hh,ha,hn⟩
    exact hn (h X hs p a hl hh ha)
  · intro h X hs p a hl hh ha
    by_contra hn
    exact h ⟨X,hs,p,a,hl,hh,ha,hn⟩

theorem bsd_residual_bounds_exact :
    ((∀ E, 2≤ATK.BSDRefinada.modeloCompleto.analyticRank E →
      ATK.OrientedZero.QualifiedZero .arithmeticRank (ATK.ClosedMathReal.rankResidual ATK.BSDRefinada.modeloCompleto E)) ∧
      BSD.produtorO7 ATK.BSDRefinada.modeloCompleto) ↔
      ¬ ObstrucaoBSDResiduoQ ATK.BSDRefinada.modeloCompleto := by
  rw [obstrucaoBSDResiduo_iff_classical]
  constructor
  · rintro ⟨h,hF⟩ ⟨E,⟨h2,hne⟩|hf⟩
    · exact hne ((rankResidual_qualified_iff _ E).mp (h E h2))
    · exact hf (hF E)
  · intro h
    refine ⟨?_,?_⟩
    · intro E h2
      have heq : ATK.BSDRefinada.modeloCompleto.rank E = ATK.BSDRefinada.modeloCompleto.analyticRank E := by
        by_contra hn
        exact h ⟨E,Or.inl ⟨h2,hn⟩⟩
      exact (rankResidual_qualified_iff _ E).mpr heq
    · intro E
      by_contra hn
      exact h ⟨E,Or.inr hn⟩

theorem ns_finitude_excludes_obstruction
    (hB3 : NS.ponteB3 ATK.LigacaoNS.modeloNS)
    (h : ∀ u, ATK.LigacaoNS.modeloNS.Admissible u → ∀ T : ℝ, 0<T →
      ATK.LigacaoNS.modeloNS.SmoothOn u T → nsResidual ATK.LigacaoNS.modeloNS u T < ⊤) :
    ¬ ObstrucaoNS ATK.LigacaoNS.modeloNS :=
  (ns_iff_sem_obstrucao _).mp (NS.fecha hB3 (ns_from_inclusive h))

end ATK.Obstrucoes

namespace ATK.ResiduoYM
open ATK.ClosedMathReal
theorem positive_margin_exact (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) :
    (∀ G, Y.CompactSimple G → 0 < ymMargin Y G) ↔ ¬ ObstrucaoO8 Y := by
  exact O8_iff_sem_obstrucaoQ Y
theorem positive_margin_clay_iff (Y : ATK.Conditional.YangMills.YMModel.{0,0,0})
    (hB7 : ATK.Conditional.YangMills.OSReconstruction Y) (hC : OSConverse Y) :
    (∀ G, Y.CompactSimple G → 0 < ymMargin Y G) ↔ ATK.Conditional.YangMills.ClayYMQ Y :=
  ((ATK.Conditional.YangMills.constructiveYM4D_iff_classical Y).trans (ym_iff_O8 hB7 hC).symm).trans
    (ATK.Conditional.YangMills.clayYM_iff_classical Y).symm
end ATK.ResiduoYM



#print axioms ATK.Obstrucoes.beal_cardinality_exact
#print axioms ATK.Obstrucoes.hodge_middle_cardinality_exact
#print axioms ATK.Obstrucoes.bsd_residual_bounds_exact
#print axioms ATK.Obstrucoes.ns_finitude_excludes_obstruction
#print axioms ATK.ResiduoYM.positive_margin_exact
#print axioms ATK.ResiduoYM.positive_margin_clay_iff
#print axioms ATK.Coexistence.residualCard_exact
#print axioms ATK.Coexistence.frontier_from_exact_card
