namespace ATK.ClosureLinks
inductive Outcome (P : Prop) : Type
  | proved : P → Outcome P
  | refuted : (P → False) → Outcome P

def Chain (P : Nat → Prop) (n : Nat) : Prop :=
  ∀ k, k < n → P k → P (k+1)

theorem chain_transfer (P : Nat → Prop) (n : Nat)
    (h : Chain P n) (base : P 0) : P n := by
  induction n with
  | zero => exact base
  | succ n ih =>
    apply h n (Nat.lt_succ_self n)
    apply ih
    intro k hk
    exact h k (Nat.lt_trans hk (Nat.lt_succ_self n))

theorem refutation_backwards {P Q : Prop} (f : P → Q)
    (h : Q → False) : P → False := fun p => h (f p)

theorem compose {P Q R : Prop} (f : P → Q) (g : Q → R) :
    P → R := fun p => g (f p)

def TerminalWitness (P : Fin 7 → Prop) : Type :=
  (i : Fin 7) → Outcome (P i)

end ATK.ClosureLinks
