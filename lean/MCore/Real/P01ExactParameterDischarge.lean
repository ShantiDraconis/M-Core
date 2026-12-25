import MCore.Real.P01GlobalParserBound
import MCore.Real.CanonicalSATParserNTM

namespace MCore.Real.P01ExactParameterDischarge

open CanonicalFinalProof
open CanonicalSATParserMachine
open CanonicalSATParserAttack
open CanonicalSATRecursiveParserSimulation
open CanonicalSATParserNTM

/-- The exact global parser witness previously verified in P01GlobalParserBound. -/
def parserWitness : SlotParserMachineSimulationCertificate :=
  P01GlobalParserBound.slot_parser_machine_simulation_certificate

/-- The original existential parser gap is inhabited by this same witness. -/
theorem parserGap : ParserSimulationGap := ⟨parserWitness⟩

/-- The original simulation consumer receives the complete witness. -/
theorem simulation_correct_proved :
    ∀ bits : BitString,
      parserAccepting
          (parserMachine.run
            (parserTimeBound bits.length)
            (initialTMConfig parserMachine bits)).state = true
        ↔ ∃ c : CircuitK1.Circuit,
            CanonicalCircuitBits.decodeCircuit bits = some c :=
  simulation_correct parserWitness

/-- Supply the exact witness rather than assuming the operational gap. -/
theorem parserSimulationGap_closes_proved : CanonicalRecursiveParserOperationalGap :=
  parserSimulationGap_closes parserGap

/-- The same producer supplies the NTM parser consumer, without an extra gap. -/
theorem parserSimulationGap_to_ntm_phase_proved : Nonempty ParserNTMPhaseCertificate :=
  parserSimulationGap_to_ntm_phase parserGap

#print axioms parserWitness
#print axioms parserGap
#print axioms simulation_correct_proved
#print axioms parserSimulationGap_closes_proved
#print axioms parserSimulationGap_to_ntm_phase_proved

end MCore.Real.P01ExactParameterDischarge
