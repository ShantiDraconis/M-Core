import ATK.BealPrimeMultiplierSieve20261231

namespace ATK.BealPrimeMultiplierSieve

/-- When the arithmetic lower certificate is itself prime, the independently
defined global minimum is this exact integer, by both inequalities. -/
theorem exactFloor_eq_sievedFloor_of_prime {m : ℕ} (hm : IsPrimePow m)
    (ho : Odd m) (hp : (sievedFloor m).Prime) :
    exactFloor m=sievedFloor m := by
  have hd : m∣sievedFloor m-1 := by
    unfold sievedFloor
    refine ⟨2*multiplierFloor m,?_⟩
    rw [Nat.add_sub_cancel]
    ring
  exact le_antisymm (exactFloor_le_prime hm ho hp hd)
    (sievedFloor_le_exactFloor hm ho)

theorem exact_channel_floors :
    exactFloor 7=29 ∧ exactFloor 13=53 ∧ exactFloor 17=103 ∧
    exactFloor 19=191 ∧ exactFloor 25=101 ∧ exactFloor 27=109 ∧ exactFloor 31=311 := by
  have hp := exact_floor_examples_prime
  have h := exact_floor_examples
  have hp25 : IsPrimePow (25:ℕ) := (isPrimePow_nat_iff 25).mpr
    ⟨5,2,by decide,by decide,by decide⟩
  have hp27 : IsPrimePow (27:ℕ) := (isPrimePow_nat_iff 27).mpr
    ⟨3,3,by decide,by decide,by decide⟩
  exact ⟨(exactFloor_eq_sievedFloor_of_prime (by decide : Nat.Prime 7).isPrimePow (by decide) hp.1).trans h.1,
    (exactFloor_eq_sievedFloor_of_prime (by decide : Nat.Prime 13).isPrimePow (by decide) hp.2.1).trans h.2.1,
    (exactFloor_eq_sievedFloor_of_prime (by decide : Nat.Prime 17).isPrimePow (by decide) hp.2.2.1).trans h.2.2.1,
    (exactFloor_eq_sievedFloor_of_prime (by decide : Nat.Prime 19).isPrimePow (by decide) hp.2.2.2.1).trans h.2.2.2.1,
    (exactFloor_eq_sievedFloor_of_prime hp25 (by decide) hp.2.2.2.2.1).trans h.2.2.2.2.1,
    (exactFloor_eq_sievedFloor_of_prime hp27 (by decide) hp.2.2.2.2.2.1).trans h.2.2.2.2.2.1,
    (exactFloor_eq_sievedFloor_of_prime (by decide : Nat.Prime 31).isPrimePow (by decide) hp.2.2.2.2.2.2).trans h.2.2.2.2.2.2⟩

/-- A proved strict quantitative strengthening relative to the old
2m+1 threshold, not a purported counterexample to Beal. -/
theorem old_threshold_strictly_improved_at_seven :
    2*7+1<exactFloor 7 := by
  rw [exact_channel_floors.1]
  decide

#print axioms exactFloor_eq_sievedFloor_of_prime
#print axioms exact_channel_floors
#print axioms old_threshold_strictly_improved_at_seven
end ATK.BealPrimeMultiplierSieve
