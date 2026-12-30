import ATK.TerminalObligationAudit
import ATK.BSDContinuationBound
import ATK.NSCriterio

/-! One conditional compositor for the frozen seven positive terminal statements.
The ten fields are mathematical inputs, not certificates. B3, B4 and Mordell–Weil
are supplied by existing proofs. O7 supplies modularity. Hodge still requires
faithful constructions C; YM is the chosen OS statement, not YMNucleo alone. -/
namespace ATK.ExactGlobalFrontierOS

open ATK.Termos

structure Frontier (C : ATK.HodgeOficial.ConstrucoesHodge) : Prop where
  rh : RH.produtorQ
  beal : Beal.produtor
  ns : NS.produtorO3 ATK.LigacaoNS.modeloNS
  pnp : PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  bsdLow : BSD.ponteB6 ATK.BSDRefinada.modeloCompleto
  bsdHigh : BSD.produtorO6 ATK.BSDRefinada.modeloCompleto
  bsdRefined : BSD.produtorO7 ATK.BSDRefinada.modeloCompleto
  hodgeKnown : Hodge.ponteB5 (ATK.HodgeOficial.modelo C)
  hodgeMiddle : Hodge.produtorO5 (ATK.HodgeOficial.modelo C)
  ymOS : ATK.YMOS.YM_OS

/-- The seven positive results, with no additional open premises beyond Frontier.
This theorem does not inhabit Frontier. -/
theorem closedMathOS {C : ATK.HodgeOficial.ConstrucoesHodge} (w : Frontier C) :
    ∀ i, MCore.Terminal.seteEnunciadosOS C i := by
  intro i
  fin_cases i
  · change ATK.EnunciadosOficiais.RH
    exact RH.fecha w.rh
  · change ATK.EnunciadosOficiais.PNP
    exact ATK.EnunciadosOficiais.pnp_iff_modelo.mpr (PNP.fecha ATK.ObligationsClosed.B4 w.pnp)
  · change ATK.EnunciadosOficiais.NS
    exact ATK.LigacaoNS.clayA_iff.mp (NS.fecha ATK.NSCriterio.criterio w.ns)
  · change ATK.YMOS.YM_OS
    exact w.ymOS
  · change ATK.EnunciadosOficiais.BSD
    exact ATK.BSDContinuationBound.full_of_remaining_proved w.bsdLow w.bsdHigh w.bsdRefined
  · change ATK.EnunciadosOficiais.Hodge C
    exact (ATK.EnunciadosOficiais.hodge_iff_modelo C).mpr (Hodge.fecha w.hodgeKnown w.hodgeMiddle)
  · change ATK.EnunciadosOficiais.Beal
    exact Beal.fecha w.beal

/-- Genuine positive witnesses, conditional on the ten mathematical inputs. -/
def finalRootOS {C : ATK.HodgeOficial.ConstrucoesHodge} (w : Frontier C) :
    MCore.Terminal.FINAL_ROOT_SETE_OS C :=
  fun i => PSum.inl (closedMathOS w i)

end ATK.ExactGlobalFrontierOS

#print axioms ATK.ExactGlobalFrontierOS.closedMathOS
#print axioms ATK.ExactGlobalFrontierOS.finalRootOS
