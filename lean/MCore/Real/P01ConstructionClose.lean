import MCore.Real.P01RawTotalizationProducer
import MCore.Real.P01VerifierComposition
import MCore.Real.P01FinalCertificate

namespace MCore
namespace Real
namespace P01ConstructionClose

open CanonicalFinalProof
open CanonicalCircuitBits
open CanonicalSATBoundary
open P01FinalCertificate

/-!
T1.4 fail-closed terminal boundary.

T1.1, T1.2 and T1.3 now provide:
* a no-hypothesis canonical parser simulation;
* a finite-control nondeterministic witness generator with polynomial bound;
* exact verifier semantics and the SATBits witness relation.

The remaining theorem is intentionally not manufactured here. To close T1,
the repository must define a concrete P01MachineConstruction whose single
canonical NTM implements the full parser -> witness -> verifier execution and
proves total polynomial halting plus exact SATBits acceptance.

This file keeps that delta explicit and provides only the sound promotion map.
-/

/-- Exact remaining T1 terminal obligation. -/
abbrev IntegratedSATNTMConstruction :=
  P01MachineConstruction

/-- A genuine integrated construction closes the canonical SAT-in-NP gate. -/
theorem integrated_construction_closes_T1
    (C : IntegratedSATNTMConstruction) :
    CanonicalSATNTMAttack.CanonicalSATMachineClosure :=
  construction_closes_p01 ⟨C⟩

/-- The final endpoint after T1 is exactly SATInNPGap for the canonical encoding. -/
theorem integrated_construction_gives_sat_in_np
    (C : IntegratedSATNTMConstruction) :
    SATInNPGap circuitBitEncoding :=
  integrated_construction_closes_T1 C

#print axioms MCore.Real.P01ConstructionClose.integrated_construction_closes_T1
#print axioms MCore.Real.P01ConstructionClose.integrated_construction_gives_sat_in_np

/-- Recovered from the T1.D promotion version; same original P01ConstructionGap. -/
abbrev T1DTarget : Prop := P01ConstructionGap

theorem t1d_promotes (h : T1DTarget) :
    CanonicalSATNTMAttack.CanonicalSATMachineClosure :=
  construction_closes_p01 h

#print axioms t1d_promotes

end P01ConstructionClose
end Real
end MCore

namespace MCore.Real.P01ConstructionClose

/-! Exact parameter applications in the original consumer module. -/
def integrated_construction_closed : IntegratedSATNTMConstruction :=
  P01RawTotalizationProducer.exactConstruction
theorem integrated_consumer_closed : CanonicalSATNTMAttack.CanonicalSATMachineClosure :=
  integrated_construction_closes_T1 integrated_construction_closed
theorem t1d_target_closed : T1DTarget :=
  ⟨integrated_construction_closed⟩
theorem t1d_consumer_closed : CanonicalSATNTMAttack.CanonicalSATMachineClosure :=
  t1d_promotes t1d_target_closed
#print axioms integrated_construction_closed
#print axioms integrated_consumer_closed
#print axioms t1d_target_closed
#print axioms t1d_consumer_closed

end MCore.Real.P01ConstructionClose
