import ATK.FinalRootClayBeal
import ATK.BSDRankUnconditionalBridge

namespace ATK.FinalRootReducedNine
theorem fecha {C : ATK.HodgeOficial.ConstrucoesHodge}
    (rh : ATK.Termos.RH.produtorQ)
    (o : ATK.FinalRootClayBeal.ObrigacoesNovas C)
    (lefschetz : ATK.Termos.Hodge.ponteB5 (ATK.HodgeOficial.modelo C))
    (gzk : ATK.Termos.BSD.ponteB6 ATK.BSDRefinada.modeloCompleto) :
    ATK.FinalRootClayBeal.FINAL_ROOT_CLAY_BEAL C := by
  have hRank := ATK.Conditional.BSD.bsd_rank_conditional gzk o.r05
  exact ATK.FinalRootClayBeal.fecha rh o
    ⟨lefschetz, gzk, ATK.BSDRankUnconditionalBridge.modularidade_of_rank hRank⟩
end ATK.FinalRootReducedNine
#print axioms ATK.FinalRootReducedNine.fecha
