import ATK.UMRFFinalRootGate
import ATK.FinalRootSpec
import ATK.BSDRankUnconditionalBridge

namespace ATK.UMRFRealBinding
open ATK.Termos

def realObligations (H : ATK.Conditional.Hodge.HodgeModel.{0,0})
    (Y : ATK.Conditional.YangMills.YMModel.{0,0,0}) :
    ATK.UMRFFinalRootGate.Obligations where
  rh := RH.produtorQ
  beal := Beal.produtor
  ns := NS.produtorO3 ATK.LigacaoNS.modeloNS
  pnp := PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  hodge := Hodge.produtorO5 H
  bsdRank := BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdLeading := BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  ym := YM.produtorO8 Y

theorem producers_of_real {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (L : ATK.ClosedMathReal.LacunasQ H Y) :
    ATK.UMRFFinalRootGate.Closed (realObligations H Y) :=
  ⟨L.rh,L.beal,L.nsO3,L.pnp,L.hodgeO5,L.bsdO6,L.bsdO7,L.ymO8⟩

theorem producers_of_root {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}} {c f p e : Prop}
    (r : ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f p e)) :
    ATK.UMRFFinalRootGate.Closed (realObligations H Y) :=
  producers_of_real (ATK.FinalRootSpec.lacunas_de_final_root_real r)

#print axioms producers_of_real
#print axioms producers_of_root
end ATK.UMRFRealBinding
