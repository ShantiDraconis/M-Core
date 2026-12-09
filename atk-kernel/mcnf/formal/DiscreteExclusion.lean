import Lean
namespace DiscreteExclusion
theorem eventual_zero_of_monotone (f : Nat → Nat)
    (mono : ∀ a b, a ≤ b → f a ≤ f b)
    (tail : ∃ N, ∀ n, N ≤ n → f n < 1) : ∀ n, f n = 0 := by
  obtain ⟨N, hN⟩ := tail
  intro n
  have h := mono n (max n N) (Nat.le_max_left n N)
  have hz := hN (max n N) (Nat.le_max_right n N)
  omega
theorem persistent_exception (f : Nat → Nat)
    (mono : ∀ a b, a ≤ b → f a ≤ f b)
    (n : Nat) (hn : 0 < f n) : ∀ m, n ≤ m → 0 < f m :=
  fun m hm => Nat.lt_of_lt_of_le hn (mono n m hm)
theorem bounded_count_not_zero :
    ∃ f : Nat → Nat, (∀ a b, a ≤ b → f a ≤ f b) ∧
      (∀ n, f n ≤ 1) ∧ (∃ n, f n ≠ 0) := by
  exact ⟨fun _ => 1, fun _ _ _ => Nat.le_refl 1, fun _ => Nat.le_refl 1, ⟨0, by decide⟩⟩
#print axioms eventual_zero_of_monotone
#print axioms persistent_exception
#print axioms bounded_count_not_zero
end DiscreteExclusion
