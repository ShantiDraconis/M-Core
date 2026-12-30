import ATK.PassPropagation
import ATK.ObligationsClosed

namespace ATK.ProducerPropagation
open ATK.ClosedMath ATK.FinalRoot ATK.PassPropagation

-- Each conclusion requires actual proof terms. These are conditional adapters.
theorem rh_from_producer {M : Models} (o : Produtores M) :
    RiemannHypothesis :=
  forward o.rh ATK.ForaDaLinha.riemann_iff_vazio.mpr

theorem beal_from_producer {M : Models} (b : PontesRestantes M)
    (o : Produtores M) : ATK.Conditional.Beal.BealConjectureQ :=
  ATK.BealCompleto.beal_de_pontes_e_residual b.fermat b.darmonMerel o.beal

-- Discharge B3 and B4 with existing concrete proof declarations.
theorem ns_concrete
    (o : ATK.Conditional.NavierStokes.EnstrophyAPrioriBoundQ ATK.LigacaoNS.modeloNS) :
    ATK.Conditional.NavierStokes.ClayStatementA ATK.LigacaoNS.modeloNS :=
  forward o (ATK.Conditional.NavierStokes.ns_conditional ATK.ObligationsClosed.B3)

theorem pnp_concrete
    (o : ATK.Conditional.PvsNP.SATNotInP ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT) :
    ATK.Conditional.PvsNP.PneNPQ ATK.ModeloPNP.modeloPNP :=
  forward o (ATK.Conditional.PvsNP.pvsnp_conditional ATK.ObligationsClosed.B4)

theorem hodge_from_producer {M : Models} (b : PontesRestantes M)
    (o : Produtores M) : ATK.Conditional.Hodge.HodgeConjectureQ M.hodge :=
  forward o.hodge (ATK.Conditional.Hodge.hodge_conditional b.lefschetz)

theorem bsd_from_producers {M : Models} (b : PontesRestantes M)
    (o : Produtores M) : ATK.Conditional.BSD.BSDFull M.bsd :=
  joint o.bsdRank o.bsdRefined
    (fun h => ATK.Conditional.BSD.bsd_conditional b.grossZagierKolyvagin h.1 h.2)

theorem ym_from_producer {M : Models} (b : PontesRestantes M)
    (o : Produtores M) : ATK.Conditional.YangMills.ClayYMQ M.ym :=
  forward o.ym (ATK.Conditional.YangMills.ym_conditional b.osterwalderSchrader)

-- No terminal conjecture is claimed; Poincare needs a separate faithful target.
end ATK.ProducerPropagation

#print axioms ATK.ProducerPropagation.rh_from_producer
#print axioms ATK.ProducerPropagation.beal_from_producer
#print axioms ATK.ProducerPropagation.ns_concrete
#print axioms ATK.ProducerPropagation.pnp_concrete
#print axioms ATK.ProducerPropagation.hodge_from_producer
#print axioms ATK.ProducerPropagation.bsd_from_producers
#print axioms ATK.ProducerPropagation.ym_from_producer
