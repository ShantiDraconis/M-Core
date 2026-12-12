import ATK.SemanticAudit
namespace ATK.CertificateIntegration
/-- Transport only across a demonstrated equivalence of statements. -/
theorem transport {P Q : Prop} (h : P ↔ Q) (p : P) : Q := h.mp p
theorem recovered : ATK.FinalRootSystemWitness.RecoveredWitness :=
  ATK.FinalRootSystemWitness.recovered_witness
#print axioms recovered
end ATK.CertificateIntegration
