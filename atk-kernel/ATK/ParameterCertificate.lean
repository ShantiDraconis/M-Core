import ATK.BilateralConvergence
namespace ATK.ParameterCertificate
structure Certificate (P : Prop) (Theta : Type) (Valid : Theta → Prop) where
  parameters : Theta
  validation : Valid parameters
  terminal : PSum P (¬ P)
def Family {ι : Type} (P : ι → Prop) (Theta : ι → Type)
    (Valid : (i : ι) → Theta i → Prop) :=
  (i : ι) → Certificate (P i) (Theta i) (Valid i)
def terminalFamily {ι : Type} {P : ι → Prop} {Theta : ι → Type}
    {Valid : (i : ι) → Theta i → Prop}
    (c : Family P Theta Valid) : (i : ι) → PSum (P i) (¬ P i) :=
  fun i => (c i).terminal
def fromResidual {P : Prop} (b : ATK.ComplementaryRoot.ResidualBridge P)
    (e : PSum (b.residual = 0) (0 < b.residual)) :
    Certificate P ℝ (fun r => r = b.residual ∧ 0 ≤ r) :=
  ⟨b.residual, ⟨rfl, b.nonneg⟩, ATK.ComplementaryRoot.close b e⟩
end ATK.ParameterCertificate
#print axioms ATK.ParameterCertificate.terminalFamily
#print axioms ATK.ParameterCertificate.fromResidual
