import ATK.BealTriadic20261231

namespace ATK.BealPowerGapBounds
open ATK.BealFermatDescent

/-- The exact geometric quotient is bounded by both endpoint derivatives,
with no division or discarded terms. -/
theorem quotient_endpoint_bounds (b c n : ℕ) (hbc : b ≤ c) :
    (n+1)*b^n ≤ geometricDifference b c (n+1) ∧
    geometricDifference b c (n+1) ≤ (n+1)*c^n := by
  induction n with
  | zero => simp [geometricDifference]
  | succ n ih =>
    rw [geometricDifference]
    have h₁ := Nat.pow_le_pow_left hbc (n+1)
    have h₂ := Nat.mul_le_mul_left b ih.1
    have h₃ := Nat.mul_le_mul_left b ih.2
    have h₄ := Nat.mul_le_mul_right ((n+1)*c^n) hbc
    constructor
    · calc
        (n+1+1)*b^(n+1) = b^(n+1)+b*((n+1)*b^n) := by rw [pow_succ]; ring
        _ ≤ c^(n+1)+b*geometricDifference b c (n+1) := Nat.add_le_add h₁ h₂
    · calc
        c^(n+1)+b*geometricDifference b c (n+1) ≤ c^(n+1)+b*((n+1)*c^n) := Nat.add_le_add_left h₃ _
        _ ≤ c^(n+1)+c*((n+1)*c^n) := Nat.add_le_add_left h₄ _
        _ = (n+1+1)*c^(n+1) := by rw [pow_succ]; ring

/-- Exact quotient factorization bounds the entire primitive difference,
including its integer separation. -/
theorem difference_endpoint_bounds {b c d : ℕ} (hc : c = b+d) (n : ℕ) :
    d*((n+1)*b^n)+b^(n+1) ≤ c^(n+1) ∧
    c^(n+1) ≤ d*((n+1)*c^n)+b^(n+1) := by
  have hg := geometricDifference_factor hc (n+1)
  have hb := quotient_endpoint_bounds b c n (by omega)
  have hl := Nat.mul_le_mul_left d hb.1
  have hu := Nat.mul_le_mul_left d hb.2
  omega

/-- Transport to the original independent exponents y,z with a common
positive divisor. The reduced bases are exact powers, not fitted parameters. -/
theorem common_order_solution_bounds {a b c x u v n : ℕ} (ha : 0<a)
    (he : a^x+b^((n+1)*u)=c^((n+1)*v)) :
    ∃ d : ℕ, 0<d ∧ c^v=b^u+d ∧
      d*((n+1)*(b^u)^n) ≤ a^x ∧ a^x ≤ d*((n+1)*(c^v)^n) := by
  have hEq : a^x+(b^u)^(n+1)=(c^v)^(n+1) := by
    rw [←pow_mul,←pow_mul,mul_comm u (n+1),mul_comm v (n+1)]
    exact he
  have hbc : b^u<c^v := by
    by_contra! hh
    have hh' := Nat.pow_le_pow_left hh (n+1)
    have hpos : 0<a^x := pow_pos ha _
    omega
  let d := c^v-b^u
  have hd : c^v=b^u+d := by dsimp [d]; omega
  have hdpos : 0<d := by dsimp [d]; omega
  have hb := difference_endpoint_bounds hd n
  exact ⟨d,hdpos,hd,by omega,by omega⟩

/-- A complete unbounded subclass is excluded: the smaller summand is below
the first admissible integer gap of the shared power order. -/
theorem no_solution_below_common_order_gap {a b c x u v n : ℕ} (ha : 0<a)
    (hsmall : a^x < (n+1)*(b^u)^n) :
    a^x+b^((n+1)*u) ≠ c^((n+1)*v) := by
  intro he
  obtain ⟨d,hd,_,hl,_⟩ := common_order_solution_bounds ha he
  have h₁ := Nat.mul_le_mul_right ((n+1)*(b^u)^n) (show 1 ≤ d by omega)
  rw [one_mul] at h₁
  omega

/-- Use both orientations of the original positive equation. -/
theorem no_solution_below_common_order_gap_swapped {a b c y u v n : ℕ} (hb : 0<b)
    (hsmall : b^y < (n+1)*(a^u)^n) :
    a^((n+1)*u)+b^y ≠ c^((n+1)*v) := by
  rw [add_comm]
  exact no_solution_below_common_order_gap hb hsmall


/-- The integer-gap obstruction for both common-order orientations. -/
def CommonOrderGapRestriction (a b c x y z : ℕ) : Prop :=
  (∀ u v n : ℕ, y=(n+1)*u → z=(n+1)*v → (n+1)*(b^u)^n ≤ a^x) ∧
  (∀ u v n : ℕ, x=(n+1)*u → z=(n+1)*v → (n+1)*(a^u)^n ≤ b^y)

theorem gap_restriction_of_solution {a b c x y z : ℕ} (ha : 0<a) (hb : 0<b)
    (he : a^x+b^y=c^z) : CommonOrderGapRestriction a b c x y z := by
  constructor
  · intro u v n hy hz
    rw [hy,hz] at he
    by_contra! hn
    exact no_solution_below_common_order_gap ha hn he
  · intro u v n hx hz
    rw [hx,hz] at he
    by_contra! hn
    exact no_solution_below_common_order_gap_swapped hb hn he

#print axioms quotient_endpoint_bounds
#print axioms difference_endpoint_bounds
#print axioms common_order_solution_bounds
#print axioms no_solution_below_common_order_gap
#print axioms no_solution_below_common_order_gap_swapped
#print axioms gap_restriction_of_solution
end ATK.BealPowerGapBounds
