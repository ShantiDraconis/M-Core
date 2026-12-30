import ATK.ExactGlobalFrontierReducedSeven
import ATK.NSEnergySafeEntry

/-! O3 is exactly equivalent to reaching a finite, explicit safe time in
the original R³ model, only for data outside already certified classes. No assertion that arbitrary data reach that time.
All seven terminal types remain unchanged. -/
open ATK.HodgeOficial
namespace ATK.ExactGlobalFrontierOS
open ATK.Termos

structure ReducedEight (C : ConstrucoesHodge) : Prop where
  rh : RH.produtorQ
  beal : ATK.BealPowerTwoResidual.ExclusaoResidualPowerTwo
  ns : ATK.NSEnergySafeEntry.HighDataReach
  pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  bsdLow : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdHigh : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdRefined : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  hodge : HodgeRemainingAfterPoint C
  ym : ATK.YMOS.YM_OS_OneHaar

theorem reducedEight_iff {C : ConstrucoesHodge} : ReducedEight C ↔ ReducedSeven C := by
  constructor
  · intro h
    exact ⟨h.rh,h.beal,ATK.NSScaledSmallDataO3.O3_iff_beyond_scaled_small_picard.mp
      (ATK.NSEnergySafeEntry.O3_iff_high_data_reach.mpr h.ns),
      h.pnp,h.bsdLow,h.bsdHigh,h.bsdRefined,h.hodge,h.ym⟩
  · intro h
    exact ⟨h.rh,h.beal,ATK.NSEnergySafeEntry.O3_iff_high_data_reach.mp
      (ATK.NSScaledSmallDataO3.O3_iff_beyond_scaled_small_picard.mpr h.ns),
      h.pnp,h.bsdLow,h.bsdHigh,h.bsdRefined,h.hodge,h.ym⟩

def finalRootReducedEight {C : ConstrucoesHodge} (hC : Coerente C) (h : ReducedEight C) :
    MCore.Terminal.FINAL_ROOT_SETE_OS C :=
  finalRootReducedSeven hC (reducedEight_iff.mp h)

end ATK.ExactGlobalFrontierOS
#print axioms ATK.ExactGlobalFrontierOS.reducedEight_iff
#print axioms ATK.ExactGlobalFrontierOS.finalRootReducedEight
