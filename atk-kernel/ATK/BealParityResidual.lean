import Mathlib

namespace Shanti.BealParityResidual

theorem square_mod_four (a : ℕ) : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
  rw [pow_two, Nat.mul_mod]
  have h : a % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases (a % 4) <;> decide

theorem odd_square_mod_four (a : ℕ) (h : a % 2 = 1) :
    a^2 % 4 = 1 := by
  have hh : a % 4 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
    exact h
  rw [pow_two, Nat.mul_mod]
  have hb : a % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases (a % 4) <;> simp_all

theorem exclude_odd_pair (A B C : ℕ)
    (ha : A % 2 = 1) (hb : B % 2 = 1) :
    A^2 + B^2 ≠ C^2 := by
  intro he
  have hm := congrArg (fun n : ℕ => n % 4) he
  rw [Nat.add_mod, odd_square_mod_four A ha, odd_square_mod_four B hb] at hm
  rcases square_mod_four C with h | h <;> omega

#print axioms square_mod_four
#print axioms odd_square_mod_four
#print axioms exclude_odd_pair
end Shanti.BealParityResidual
