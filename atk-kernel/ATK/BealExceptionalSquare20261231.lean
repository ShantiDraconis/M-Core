import ATK.BealDyadicSquareDescent20261231
namespace ATK.BealDyadicSquareDescent

private theorem parity_pow (n k : ℕ) (hk : 0<k) : n^k%2=n%2 := by
  rw [Nat.pow_mod]
  have h : n%2=0 ∨ n%2=1 := by omega
  rcases h with h|h <;> simp [h,hk.ne']

/-- The larger exceptional branch of the consecutive-power descent cannot
be a square contribution, at any common order q≥2. -/
theorem exceptional_eight_nine_not_square {A q : ℕ} (hq : 2≤q) :
    A^2+8^q ≠ 9^q := by
  intro he
  have hC : (3:ℕ)^q%2=1 := by
    rw [parity_pow _ _ (by omega)]
  have hA : A%2=1 := by
    have h := congrArg (fun n : ℕ => n%2) he
    change (A^2+8^q)%2=9^q%2 at h
    rw [Nat.add_mod, parity_pow _ _ (by decide : 0<(2:ℕ)),
      parity_pow _ _ (by omega), parity_pow _ _ (by omega)] at h
    omega
  have h8 : (8:ℕ)^q=2^(3*q) := by rw [pow_mul]; rfl
  have h9 : (9:ℕ)^q=((3:ℕ)^q)^2 := by rw [←pow_mul,mul_comm q 2,pow_mul]; rfl
  have he' : A^2+2^(3*q)=((3:ℕ)^q)^2 := by rw [←h8,←h9]; exact he
  have hCeq := odd_square_difference_dyadic_root hA hC he'
  have hle : (3:ℕ)^q≤2^(3*q-2) := by
    calc
      (3:ℕ)^q ≤ 4^q := Nat.pow_le_pow_left (by decide) _
      _ = 2^(2*q) := by rw [pow_mul]; rfl
      _ ≤ 2^(3*q-2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem exceptional_three_four_not_square {A q : ℕ} (hq : 3≤q)
    (hodd : Odd q) : A^2+3^q ≠ 4^q := by
  intro he
  obtain ⟨j,hj⟩ := hodd
  have h3 : (3:ℕ)^q%8=3 := by
    rw [show q=2*j+1 by omega,pow_succ,Nat.mul_mod,pow_mul,Nat.pow_mod]
    norm_num
  have h4 : (4:ℕ)^q%8=0 :=
    Nat.dvd_iff_mod_eq_zero.mp
      (pow_dvd_pow_of_dvd_of_le (by decide : (2:ℕ)∣4) hq)
  have hh := congrArg (fun n : ℕ => n%8) he
  change (A^2+3^q)%8=4^q%8 at hh
  rw [Nat.add_mod,h3,h4,Nat.pow_mod] at hh
  have ha := Nat.mod_lt A (by decide : 0<8)
  interval_cases A%8 <;> norm_num at hh

#print axioms exceptional_eight_nine_not_square
#print axioms exceptional_three_four_not_square
end ATK.BealDyadicSquareDescent
