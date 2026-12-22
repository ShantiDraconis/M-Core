import ATK.FinalRootClayBeal
import ATK.ParameterCertificate

namespace MCore.Terminal
def TerminalWitness (P : Prop) : Type := PSum P (¬ P)
def FINAL_ROOT_CLASSICAL (P : Fin 7 → Prop) : Type :=
  (i : Fin 7) → TerminalWitness (P i)

-- Assembly only; no witness is asserted.
def assemble (P : Fin 7 → Prop)
    (w : (i : Fin 7) → TerminalWitness (P i)) :
    FINAL_ROOT_CLASSICAL P := w

abbrev CandidateObligations (C : ATK.HodgeOficial.ConstrucoesHodge) :=
  ATK.FinalRootClayBeal.ObrigacoesNovas C
abbrev CandidateKnown (C : ATK.HodgeOficial.ConstrucoesHodge) :=
  ATK.FinalRootClayBeal.TeoremasConhecidos C

-- These are existing conditional routes, not frozen faithful statements.
#print ATK.EnunciadosOficiais.RH
#print ATK.EnunciadosOficiais.Beal
#print ATK.EnunciadosOficiais.NS
#print ATK.EnunciadosOficiais.PNP
#print ATK.LigacaoBSD.ClayBSD
#print ATK.EnunciadosOficiais.Hodge
#print ATK.YMOficial.YMNucleo
#print CandidateObligations
#print CandidateKnown
#print axioms assemble
#print axioms ATK.FinalRootClayBeal.fecha
end MCore.Terminal
