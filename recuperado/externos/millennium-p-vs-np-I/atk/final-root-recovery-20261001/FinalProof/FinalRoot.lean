import FinalProof.ComplexityKernel

namespace FinalProof

open ComplexityKernel

/-- The terminal statement is exactly the material separation proposition. -/
abbrev FINAL_ROOT_STATEMENT : Prop := PneqNP

/--
Kernel-only terminal composition.
This theorem deliberately requires the genuine material witness and introduces
no extra mathematical premise, external oracle, or fabricated proof object.
-/
theorem final_root (w : PneqNPWitness) : FINAL_ROOT_STATEMENT := by
  exact ⟨w⟩

/-- The remaining open mathematics is precisely inhabitance of PneqNPWitness. -/
theorem final_root_iff_terminal_witness :
    FINAL_ROOT_STATEMENT ↔ Nonempty PneqNPWitness := by
  rfl

end FinalProof
