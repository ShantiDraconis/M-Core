import ATK.FinalRootSpec
import ATK.TerminalReductionDelta
-- fechadores conhecidos, conferidos por tipo exato
example : ATK.Termos.NS.ponteB3 ATK.LigacaoNS.modeloNS := ATK.ObligationsClosed.B3
example : ATK.LigacaoBSD.MordellWeil := ATK.MordellWeilGeral.mordellWeil
example (h : ATK.Termos.BSD.produtorO7 ATK.BSDRefinada.modeloCompleto) : ATK.LigacaoBSD.Modularidade :=
  ATK.BSDContinuationBound.modularidade_of_refined h
#print axioms ATK.ObligationsClosed.B3
#print axioms ATK.MordellWeilGeral.mordellWeil
#print axioms ATK.BSDContinuationBound.modularidade_of_refined
