namespace ExactTruncation
structure Truncation where
  quotient : Nat
  remainder : Nat
  radix : Nat
def value (t : Truncation) : Nat := t.quotient * t.radix + t.remainder
def canonical (t : Truncation) : Prop := t.remainder < t.radix
def truncate (n b : Nat) : Truncation := ⟨n / b, n % b, b⟩
theorem reconstruction (n b : Nat) : value (truncate n b) = n := by
  unfold value truncate
  simpa [Nat.mul_comm] using (Nat.div_add_mod n b)
theorem bounded_remainder (n b : Nat) (h : 0 < b) : canonical (truncate n b) := by
  exact Nat.mod_lt n h
inductive NumericPoint where
  | exact (n : Nat)
  | fundamental
  | truncated (t : Truncation)
inductive EvidenceState where
  | unverified
  | verified
  | rejected
end ExactTruncation
