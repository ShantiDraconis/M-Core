namespace Shanti.Inhabitation

def Witness (P : Prop) : Type := PSum P (¬ P)

theorem no_both (P : Prop) : ¬ (P ∧ ¬ P) :=
  fun h => h.2 h.1

theorem witness_not_uninhabited (P : Prop) :
    ¬ (Witness P → False) :=
  fun h => h (PSum.inr (fun p => h (PSum.inl p)))

theorem no_uniform_empty (P : Prop) :
    ¬ (¬ P ∧ ¬ ¬ P) :=
  fun h => h.2 h.1

def fromPositive {P : Prop} (p : P) : Witness P := PSum.inl p
def fromNegative {P : Prop} (n : ¬ P) : Witness P := PSum.inr n

#print axioms no_both
#print axioms witness_not_uninhabited
#print axioms no_uniform_empty
end Shanti.Inhabitation
