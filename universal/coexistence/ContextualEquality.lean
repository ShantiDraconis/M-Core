namespace ContextualEquality
def EqIn {A B : Type} (f : A → B) (a b : A) : Prop := f a = f b
def successor (a b : Nat) : Prop := b = a + 1
def prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def nextPrime (p q : Nat) : Prop :=
  prime p ∧ prime q ∧ p < q ∧ ∀ r : Nat, p < r → r < q → ¬ prime r
def collapsed (a b : Nat) : Prop := EqIn (fun _ : Nat => ()) a b
theorem zero_one : collapsed 0 1 := rfl
theorem two_three : collapsed 2 3 := rfl
theorem three_four : collapsed 3 4 := rfl
theorem three_five : collapsed 3 5 := rfl
theorem successor_zero_one : successor 0 1 := rfl
theorem successor_two_three : successor 2 3 := rfl
theorem successor_three_four : successor 3 4 := rfl
theorem contextual_trans {A B : Type} (f : A → B) (a b c : A)
    (h : EqIn f a b) (k : EqIn f b c) : EqIn f a c := h.trans k
theorem arithmetic_distinct : (0 : Nat) ≠ 1 := by decide
theorem nextPrime_increasing (p q : Nat) (h : nextPrime p q) : p < q := h.2.2.1
end ContextualEquality
