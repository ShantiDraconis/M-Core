/- Exact binary core from the historical material frontier; corrects the unresolved CircuitK1.Assignment name to the producer type MCore.Real.Assignment. The old cubic verifier is not claimed. -/
import MCore.Real.P01ExactBoundedCircuitProducer

namespace MCore.Real.P01MaterialInhabitantFrontier
open MCore CanonicalFinalProof CanonicalCircuitBits P01ExactBoundedCircuitProducer P01CNFMode
structure BinaryExactCore : Prop where
  and_compose :
    ∀ (sigma : MCore.Real.Assignment)
      (witness : BitString)
      (mode : SyntaxMode)
      (left right : CircuitK1.Circuit),
      ExactBoundedCheckedCircuitRunCertificate sigma witness .cnf left →
      ExactBoundedCheckedCircuitRunCertificate sigma witness .cnf right →
      ExactBoundedCheckedCircuitRunCertificate sigma witness mode (.and left right)
  or_compose :
    ∀ (sigma : MCore.Real.Assignment)
      (witness : BitString)
      (mode : SyntaxMode)
      (left right : CircuitK1.Circuit),
      ExactBoundedCheckedCircuitRunCertificate sigma witness .clause left →
      ExactBoundedCheckedCircuitRunCertificate sigma witness .clause right →
      ExactBoundedCheckedCircuitRunCertificate sigma witness mode (.or left right)

/-- Once the two binary composers are supplied, structural recursion produces
the exact bounded certificate for every circuit and every requested syntax
mode.  All leaf/unary cases are already theorem-backed. -/
theorem exact_bounded_all_of_binary_core
    (K : BinaryExactCore)
    (sigma : MCore.Real.Assignment)
    (witness : BitString) :
    ∀ (phi : CircuitK1.Circuit) (mode : SyntaxMode),
      ExactBoundedCheckedCircuitRunCertificate sigma witness mode phi := by
  intro phi
  induction phi with
  | input i =>
      intro mode
      exact input_exact_bounded_certificate sigma witness mode i
  | const v =>
      intro mode
      exact const_exact_bounded_certificate sigma witness mode v
  | not child ih =>
      intro mode
      exact neg_exact_bounded_certificate
        sigma witness mode child (ih (childMode mode .neg))
  | and left right ihLeft ihRight =>
      intro mode
      exact K.and_compose sigma witness mode left right
        (ihLeft .cnf) (ihRight .cnf)
  | or left right ihLeft ihRight =>
      intro mode
      exact K.or_compose sigma witness mode left right
        (ihLeft .clause) (ihRight .clause)


theorem binaryExactCore : BinaryExactCore :=
  ⟨and_exact_bounded_certificate, or_exact_bounded_certificate⟩
theorem exact_bounded_all (sigma : MCore.Real.Assignment) (witness : BitString) :
    ∀ (phi : CircuitK1.Circuit) (mode : SyntaxMode), ExactBoundedCheckedCircuitRunCertificate sigma witness mode phi :=
  exact_bounded_all_of_binary_core binaryExactCore sigma witness
#print axioms binaryExactCore
#print axioms exact_bounded_all
end MCore.Real.P01MaterialInhabitantFrontier

