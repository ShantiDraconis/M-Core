import ATK.ExactGlobalFrontierOS
import ATK.YMOSPermutationFromLimit

/-! Exact consumer replay: replace only the YM input by the equivalent
reduced condition. The original seven positive terminal types are unchanged.
No proof of the remaining ten mathematical fields is asserted. -/
namespace ATK.ExactGlobalFrontierOS
open ATK.Termos

def finalRootOSWithoutOS3 {C : ATK.HodgeOficial.ConstrucoesHodge}
    (rh : RH.produtorQ) (beal : Beal.produtor)
    (ns : NS.produtorO3 ATK.LigacaoNS.modeloNS)
    (pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT)
    (lo : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto)
    (hi : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto)
    (refined : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto)
    (hk : Hodge.ponteB5 (ATK.HodgeOficial.modelo C))
    (ho : Hodge.produtorO5 (ATK.HodgeOficial.modelo C))
    (ym : ATK.YMOS.YM_OS_SemOS3) : MCore.Terminal.FINAL_ROOT_SETE_OS C :=
  finalRootOS ⟨rh, beal, ns, pnp, lo, hi, refined, hk, ho,
    ATK.YMOS.ym_os_iff_semOS3.mpr ym⟩

end ATK.ExactGlobalFrontierOS
#print axioms ATK.ExactGlobalFrontierOS.finalRootOSWithoutOS3
