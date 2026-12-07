import ATK.PassRoot
namespace ATK.PassPropagation

-- Proof-producing rules: no Boolean status can supply a mathematical premise.
theorem forward {P Q : Prop} (p : P) (bridge : P → Q) : Q := bridge p
theorem compose {P Q R : Prop} (a : P → Q) (b : Q → R) : P → R :=
  fun p => b (a p)
theorem alternative {P Q R : Prop} (h : P ∨ Q) (a : P → R) (b : Q → R) : R :=
  h.elim a b
theorem joint {P Q R : Prop} (p : P) (q : Q) (bridge : P ∧ Q → R) : R :=
  bridge ⟨p,q⟩
theorem obstruction {P Q : Prop} (bridge : P → Q) (h : ¬ Q) : ¬ P :=
  fun p => h (bridge p)
theorem equivalence_transfer {P Q : Prop} (h : P ↔ Q) (p : P) : Q := h.mp p

-- A strictly increasing rank along edges rules out a directed return path.
theorem no_return {N : Type} (rank : N → Nat) (a b : N)
    (ab : rank a < rank b) (ba : rank b < rank a) : False :=
  (Nat.lt_asymm ab) ba

end ATK.PassPropagation
#print axioms ATK.PassPropagation.forward
#print axioms ATK.PassPropagation.compose
#print axioms ATK.PassPropagation.alternative
#print axioms ATK.PassPropagation.joint
#print axioms ATK.PassPropagation.obstruction
#print axioms ATK.PassPropagation.equivalence_transfer
#print axioms ATK.PassPropagation.no_return
