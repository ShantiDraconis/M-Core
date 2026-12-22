import ATK.ResidualResolution

namespace ATK.UniversalResolution
open ATK.ClosureLinks

/-- A verified index is a subtype, not a nullable status. -/
def VerifiedRoot (I : Type) (Valid : I → Prop) : Type :=
  { i : I // Valid i }

def JointResolution (P : Fin 7 → Prop) : Type :=
  (i : Fin 7) → Outcome (P i)

def resolveResiduals {P C R : Fin 7 → Prop}
    (decompose : ∀ i, P i ↔ C i ∧ R i)
    (common : ∀ i, C i)
    (residual : JointResolution R) : JointResolution P :=
  fun i => residualResolution (decompose i) (common i) (residual i)

theorem positiveTransfer {P Q : Prop} (h : P → Q) (p : P) : Q := h p

theorem negativeTransfer {P Q : Prop} (h : P → Q) (nq : ¬ Q) : ¬ P :=
  fun p => nq (h p)

theorem noConflict {P : Prop} (p : P) (n : ¬ P) : False := n p

/-- Construct a root only from an explicit verified correspondence. -/
def rootFromResolution {I : Type} {Valid : I → Prop}
    {P : Fin 7 → Prop} (w : JointResolution P)
    (index : JointResolution P → I)
    (sound : ∀ x, Valid (index x)) : VerifiedRoot I Valid :=
  ⟨index w, sound w⟩

end ATK.UniversalResolution
