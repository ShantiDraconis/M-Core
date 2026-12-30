import ATK.ExactGlobalFrontierReducedSix
import ATK.NSScaledSmallDataO3

/-! Preserve the original seven terminal target types; O3 now excludes
the scale-sensitive small initial moment class in addition to Picard and
zero data. This is not a proof of the remaining O3 field. -/
open ATK.HodgeOficial
namespace ATK.ExactGlobalFrontierOS
open ATK.Termos

structure ReducedSeven (C : ConstrucoesHodge) : Prop where
  rh : RH.produtorQ
  beal : ATK.BealPowerTwoResidual.ExclusaoResidualPowerTwo
  ns : ATK.NSScaledSmallDataO3.O3BeyondScaledSmallPicard
  pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  bsdLow : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdHigh : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdRefined : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  hodge : HodgeRemainingAfterPoint C
  ym : ATK.YMOS.YM_OS_OneHaar

theorem reducedSeven_iff {C : ConstrucoesHodge} : ReducedSeven C ↔ ReducedSix C := by
  constructor
  · intro h
    exact ⟨h.rh, h.beal, ATK.NSTerminalLocalDischarge.O3_iff_beyond_picard.mp
      (ATK.NSScaledSmallDataO3.O3_iff_beyond_scaled_small_picard.mpr h.ns),
      h.pnp, h.bsdLow, h.bsdHigh, h.bsdRefined, h.hodge, h.ym⟩
  · intro h
    exact ⟨h.rh, h.beal, ATK.NSScaledSmallDataO3.O3_iff_beyond_scaled_small_picard.mp
      (ATK.NSTerminalLocalDischarge.O3_iff_beyond_picard.mpr h.ns),
      h.pnp, h.bsdLow, h.bsdHigh, h.bsdRefined, h.hodge, h.ym⟩

def finalRootReducedSeven {C : ConstrucoesHodge} (hC : Coerente C) (h : ReducedSeven C) :
    MCore.Terminal.FINAL_ROOT_SETE_OS C :=
  finalRootReducedSix hC (reducedSeven_iff.mp h)

end ATK.ExactGlobalFrontierOS
#print axioms ATK.ExactGlobalFrontierOS.reducedSeven_iff
#print axioms ATK.ExactGlobalFrontierOS.finalRootReducedSeven
