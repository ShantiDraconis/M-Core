import ATK.ClosedMathReal
import ATK.MordellWeilGeral

namespace ATK.RecoveredComposition

open ATK.Termos ATK.ClosedMathReal

/-- Remaining inputs after reuse of the existing Mordell-Weil theorem.
    RH remains explicit until the external proof is integrated. -/
theorem closedMath_recovered
    {H : ATK.Conditional.Hodge.HodgeModel.{0, 0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}}
    (rh : RH.produtor)
    (beal : Beal.produtor)
    (nsB3 : NS.ponteB3 ATK.LigacaoNS.modeloNS)
    (nsO3 : NS.produtorO3 ATK.LigacaoNS.modeloNS)
    (pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT)
    (modularidade : ATK.LigacaoBSD.Modularidade)
    (bsdB6 : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto)
    (bsdO6 : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto)
    (bsdO7 : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto)
    (hodgeB5 : Hodge.ponteB5 H)
    (hodgeO5 : Hodge.produtorO5 H)
    (ymB7 : YM.ponteB7 Y)
    (ymO8 : YM.produtorO8 Y) :
    ClosedMathRealAlvo H Y :=
  closedMath_real {
    rh := rh
    beal := beal
    nsB3 := nsB3
    nsO3 := nsO3
    pnp := pnp
    modularidade := modularidade
    mordellWeil := ATK.MordellWeilGeral.mordellWeil
    bsdB6 := bsdB6
    bsdO6 := bsdO6
    bsdO7 := bsdO7
    hodgeB5 := hodgeB5
    hodgeO5 := hodgeO5
    ymB7 := ymB7
    ymO8 := ymO8 }

end ATK.RecoveredComposition

#print axioms ATK.MordellWeilGeral.mordellWeil
#print axioms ATK.RecoveredComposition.closedMath_recovered
