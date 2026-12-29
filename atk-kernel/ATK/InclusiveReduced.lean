import ATK.InclusiveClassical
import ATK.NSCriterio
import ATK.MordellWeilGeral

namespace ATK.ClosedMathReal
open ATK.Termos Filter Topology
/-- Use original verified B3 and Mordell-Weil terms, not additional hypotheses. -/
theorem final_root_real_from_inclusive_reduced
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}} {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    {c f pr e : Prop} (hc : c) (hf : f) (hp : pr) (he : e)
    (rh : ATK.OrientedZero.QualifiedZero .variational rhResidual) (beal : ATK.OrientedZero.QualifiedZero .diofantine bealResidual)
    (ns : ∀ u, ATK.LigacaoNS.modeloNS.Admissible u → ∀ T : ℝ, 0<T →
      ATK.LigacaoNS.modeloNS.SmoothOn u T → nsResidual ATK.LigacaoNS.modeloNS u T < ⊤)
    (pnp : ∀ χ : ATK.LigacaoPNP.Palavra → Bool,
      (∀ w, w∈ATK.ModeloPNP.SAT ↔ χ w=true) →
      ∀ A : Turing.TM2Computable ATK.LigacaoPNP.cod Computability.encodeBool χ,
      Tendsto (MCore.Accumulated.budget (MCore.Accumulated.envelope (MCore.Accumulated.trace A))) atTop atTop)
    (modularidade : ATK.LigacaoBSD.Modularidade)
    (bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto)
    (bsd : ∀ E, 2≤ATK.BSDRefinada.modeloCompleto.analyticRank E →
      ATK.OrientedZero.QualifiedZero .arithmeticRank (rankResidual ATK.BSDRefinada.modeloCompleto E))
    (bsdO7 : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto)
    (hodgeB5 : Hodge.ponteB5 H) (hodge : ATK.OrientedZero.QualifiedZero .algebraicCycle (hodgeResidual H))
    (ymB7 : YM.ponteB7 Y) (ym : ∀ G, Y.CompactSimple G → 0<ymMargin Y G) :
    Nonempty (ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)) :=
  final_root_real_from_inclusive hc hf hp he rh beal ns pnp
    modularidade bsdB6 bsd bsdO7 hodgeB5 hodge ymB7 ym
end ATK.ClosedMathReal
#print axioms ATK.ClosedMathReal.final_root_real_from_inclusive_reduced
#print axioms ATK.NSCriterio.criterioQ
#print axioms ATK.MordellWeilGeral.mordellWeil
