import ATK.ExactGlobalFrontierOS
import ATK.YMOSHaarUnique
import ATK.NSTerminalLocalDischarge
import ATK.BealEvenFLTResidual

/-! One exact positive terminal interface with the three reduced mathematical
inputs. The original OS, Beal and NS statements are reconstructed by their
kernel-verified transports; no terminal witness is asserted. -/
namespace ATK.ExactGlobalFrontierOS
open ATK.Termos

structure ReducedThree (C : ATK.HodgeOficial.ConstrucoesHodge) : Prop where
  rh : RH.produtor
  beal : ATK.BealEvenFLTResidual.ExclusaoResidualEvenKnown
  ns : ATK.NSTerminalLocalDischarge.O3BeyondPicard
  pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  bsdLow : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdHigh : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdRefined : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  hodgeKnown : Hodge.ponteB5 (ATK.HodgeOficial.modelo C)
  hodgeMiddle : Hodge.produtorO5 (ATK.HodgeOficial.modelo C)
  ym : ATK.YMOS.YM_OS_OneHaar

/-- Equivalent frontier: none of the three reductions changes the old type. -/
theorem reducedThree_iff {C : ATK.HodgeOficial.ConstrucoesHodge} : ReducedThree C ↔ Frontier C := by
  constructor
  · intro h
    exact ⟨h.rh, Beal.exato.mpr (ATK.BealEvenFLTResidual.beal_iff_residual_even_known.mpr h.beal),
      (ATK.Conditional.NavierStokes.EnstrophyAPrioriBound_iff_real _).mp (ATK.NSTerminalLocalDischarge.O3_iff_beyond_picard.mpr h.ns),
      h.pnp, h.bsdLow, h.bsdHigh, h.bsdRefined, h.hodgeKnown, h.hodgeMiddle,
      ATK.YMOS.ym_os_iff_oneHaar.mpr h.ym⟩
  · intro h
    exact ⟨h.rh, ATK.BealEvenFLTResidual.beal_iff_residual_even_known.mp (Beal.fecha h.beal),
      ATK.NSTerminalLocalDischarge.O3_iff_beyond_picard.mp ((ATK.Conditional.NavierStokes.EnstrophyAPrioriBound_iff_real _).mpr h.ns),
      h.pnp, h.bsdLow, h.bsdHigh, h.bsdRefined, h.hodgeKnown, h.hodgeMiddle,
      ATK.YMOS.ym_os_iff_oneHaar.mp h.ymOS⟩

def finalRootReducedThree {C : ATK.HodgeOficial.ConstrucoesHodge} (h : ReducedThree C) :
    MCore.Terminal.FINAL_ROOT_SETE_OS C :=
  finalRootOS (reducedThree_iff.mp h)

end ATK.ExactGlobalFrontierOS
#print axioms ATK.ExactGlobalFrontierOS.reducedThree_iff
#print axioms ATK.ExactGlobalFrontierOS.finalRootReducedThree
