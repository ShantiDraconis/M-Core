import MCore.Real.P01ExactParameterDischarge
import MCore.Real.CanonicalSATRecursiveParserMachine

namespace MCore.Real.P01LegacyParameterDischarge
open CanonicalFinalProof
open CanonicalSATParserAttack
open P01ExactParameterDischarge

theorem machines_eq :
    CanonicalSATRecursiveParserMachine.parserMachine =
    CanonicalSATParserMachine.parserMachine := by
  unfold CanonicalSATRecursiveParserMachine.parserMachine CanonicalSATParserMachine.parserMachine
  congr 1
  funext q symbol
  cases symbol with
  | none => rfl
  | some b => cases b <;> rfl

def originalClosureProof : CanonicalSATRecursiveParserMachine.ParserClosureProof :=
  { halts := by
      unfold CanonicalSATRecursiveParserMachine.ParserHalts
      rw [machines_eq]
      exact parserWitness.halts
    correct := by
      unfold CanonicalSATRecursiveParserMachine.ParserCorrect
      rw [machines_eq]
      exact simulation_correct_proved }

theorem originalClosure_proved : CanonicalRecursiveParserOperationalGap :=
  CanonicalSATRecursiveParserMachine.closure_gives_operational_gap originalClosureProof

theorem legacyOperationalGap_proved : RecursiveParserOperationalGap :=
  canonical_recursive_parser_closes_legacy_gap parserSimulationGap_closes_proved

#print axioms machines_eq
#print axioms originalClosureProof
#print axioms originalClosure_proved
#print axioms legacyOperationalGap_proved

end MCore.Real.P01LegacyParameterDischarge
