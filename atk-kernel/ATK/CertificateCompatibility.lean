import ATK.FinalRootSystemTerminal
namespace ATK.CertificateCompatibility
theorem reuse {P Q : Prop} (h : P ↔ Q) (p : P) : Q := h.mp p
end ATK.CertificateCompatibility
