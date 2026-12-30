import ATK.FinalRoot

namespace ATK.VerifiedRootComposition

open ATK.ClosedMath ATK.FinalRoot

inductive ProducerPoint where
  | rh | beal | ns | pnp | hodge | bsdRank | bsdRefined | ym

def producerStatement (M : Models) : ProducerPoint → Prop
  | .rh => IsEmpty ATK.ForaDaLinha.ZeroFora
  | .beal => ATK.BealCompleto.ExclusaoResidualFinal
  | .ns => ATK.Conditional.NavierStokes.EnstrophyAPrioriBoundQ M.ns
  | .pnp => ATK.Conditional.PvsNP.SATNotInP M.cx M.sat
  | .hodge => ATK.Conditional.Hodge.MiddleCodimensionQ M.hodge
  | .bsdRank => ATK.Conditional.BSD.RankOpenQ M.bsd
  | .bsdRefined => ATK.Conditional.BSD.RefinedOpen M.bsd
  | .ym => ATK.Conditional.YangMills.ConstructiveYM4DQ M.ym

theorem producers_iff (M : Models) :
    (∀ p, producerStatement M p) ↔ Produtores M := by
  constructor
  · intro h
    exact ⟨h .rh, h .beal, h .ns, h .pnp, h .hodge,
      h .bsdRank, h .bsdRefined, h .ym⟩
  · intro h p
    cases p
    · exact h.rh
    · exact h.beal
    · exact h.ns
    · exact h.pnp
    · exact h.hodge
    · exact h.bsdRank
    · exact h.bsdRefined
    · exact h.ym

theorem compose_indexed_producers {M : Models}
    (bridges : PontesRestantes M)
    (evidence : ∀ p, producerStatement M p) : SevenStatements M :=
  raiz_de_produtores bridges ((producers_iff M).mp evidence)

theorem refuted_producer_blocks {M : Models} (p : ProducerPoint)
    (h : ¬ producerStatement M p) : ¬ Produtores M :=
  fun hp => h ((producers_iff M).mpr hp p)

end ATK.VerifiedRootComposition

#print axioms ATK.VerifiedRootComposition.producers_iff
#print axioms ATK.VerifiedRootComposition.compose_indexed_producers
