import ATK.StatusHonesto
import ATK.EvidenceCompression
import ATK.RecoveredComposition

namespace ATK.RecoveryEvidenceIntegration

open ATK.StatusHonesto ATK.EvidenceCompression

/-- Reports alone cannot establish a mathematical proposition. -/
def conservativeStatus (_ : ValorBelnap) : Status := .unknown

theorem conservative_sound (P : Prop) (v : ValorBelnap) :
    Sound P (conservativeStatus v) := by trivial

/-- A proof term, rather than a favorable report, licenses promotion. -/
theorem promote_proved {P : Prop} (h : P) : Sound P .proved := h

theorem promote_refuted {P : Prop} (h : ¬ P) : Sound P .refuted := h

end ATK.RecoveryEvidenceIntegration

#print axioms ATK.RecoveryEvidenceIntegration.conservative_sound
#print axioms ATK.RecoveryEvidenceIntegration.promote_proved
#print axioms ATK.RecoveryEvidenceIntegration.promote_refuted
