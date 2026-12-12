import Mathlib

namespace ShantiDraconis.WitnessBooks.Beal

theorem oddFourth (a : ℕ) (h : a % 2 = 1) : a ^ 4 ≡ 1 [MOD 16] := by
  change a ^ 4 % 16 = 1
  rw [Nat.pow_mod]
  have lt : a % 16 < 16 := Nat.mod_lt _ (by decide)
  have ho : a % 16 % 2 = 1 := by omega
  generalize a % 16 = k at *
  interval_cases k <;> norm_num at *

theorem evenFourth (a : ℕ) (h : a % 2 = 0) : a ^ 4 ≡ 0 [MOD 16] := by
  change a ^ 4 % 16 = 0
  rw [Nat.pow_mod]
  have lt : a % 16 < 16 := Nat.mod_lt _ (by decide)
  have he : a % 16 % 2 = 0 := by omega
  generalize a % 16 = k at *
  interval_cases k <;> norm_num at *

theorem oddCubeToOne (c : ℕ) (hc : c % 2 = 1)
    (h : c ^ 3 ≡ 1 [MOD 16]) : c ≡ 1 [MOD 16] := by
  change c ^ 3 % 16 = 1 at h
  change c % 16 = 1
  rw [Nat.pow_mod] at h
  have lt : c % 16 < 16 := Nat.mod_lt _ (by decide)
  have ho : c % 16 % 2 = 1 := by omega
  generalize c % 16 = k at *
  interval_cases k <;> norm_num at *

theorem oddPowerToOne (c z : ℕ) (hz : z % 2 = 1)
    (h : c ^ z ≡ 1 [MOD 16]) : c ≡ 1 [MOD 16] := by
  have hc : c % 2 = 1 := by
    by_contra hn
    have he : c % 2 = 0 := by omega
    have hcn : c ^ z % 2 = 0 := by
      rw [Nat.pow_mod, he, zero_pow (by omega)]; rfl
    change c ^ z % 16 = 1 at h
    omega
  have hd : z = 4 * (z / 4) + z % 4 := by omega
  have hr : c ^ z ≡ c ^ (z % 4) [MOD 16] := by
    calc
      c ^ z = (c ^ 4) ^ (z / 4) * c ^ (z % 4) := by
        conv_lhs => rw [hd, pow_add, pow_mul]
      _ ≡ 1 ^ (z / 4) * c ^ (z % 4) [MOD 16] :=
        ((oddFourth c hc).pow _).mul (Nat.ModEq.refl _)
      _ = c ^ (z % 4) := by simp
  have hm := hr.symm.trans h
  have casesZ : z % 4 = 1 ∨ z % 4 = 3 := by omega
  rcases casesZ with h1 | h3
  · simpa [h1] using hm
  · exact oddCubeToOne c hc (by simpa [h3] using hm)

/-- A valid exclusion in one explicit residual branch, not the Beal conjecture. -/
theorem right_base_one_mod_sixteen {a b c x y z : ℕ}
    (ha : a % 2 = 0) (hb : b % 2 = 1)
    (hx : 4 ∣ x) (hxpos : 0 < x) (hy : 4 ∣ y) (hz : z % 2 = 1)
    (heq : a ^ x + b ^ y = c ^ z) : c ≡ 1 [MOD 16] := by
  obtain ⟨k, hxe⟩ := hx
  obtain ⟨l, hye⟩ := hy
  have hk : k ≠ 0 := by omega
  have hA : a ^ x ≡ 0 [MOD 16] := by
    rw [hxe, pow_mul]
    simpa [zero_pow hk] using (evenFourth a ha).pow k
  have hB : b ^ y ≡ 1 [MOD 16] := by
    rw [hye, pow_mul]
    simpa using (oddFourth b hb).pow l
  have hs := hA.add hB
  rw [heq, zero_add] at hs
  exact oddPowerToOne c z hz hs

theorem evenCube (c : ℕ) (h : c % 2 = 0) : c ^ 3 ≡ 0 [MOD 8] := by
  change c ^ 3 % 8 = 0
  rw [Nat.pow_mod]
  have lt : c % 8 < 8 := Nat.mod_lt _ (by decide)
  have he : c % 8 % 2 = 0 := by omega
  generalize c % 8 = k at *
  interval_cases k <;> norm_num at *

/-- For the (4∣x, 4∣y, odd z≥3) coprime branch, one does not need to
supply the orientation: it follows from coprimality and the equation. -/
theorem coprime_branch_one_mod_sixteen {a b c x y z : ℕ}
    (hcop : Nat.Coprime a b)
    (hx : 4 ∣ x) (hxp : 0 < x) (hy : 4 ∣ y) (hyp : 0 < y)
    (hz : z % 2 = 1) (hzmin : 3 ≤ z)
    (heq : a ^ x + b ^ y = c ^ z) : c ≡ 1 [MOD 16] := by
  by_cases ha : a % 2 = 0
  · have hb : b % 2 = 1 := by
      by_contra hne
      have hbe : b % 2 = 0 := by omega
      have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hbe)
      change a.gcd b = 1 at hcop
      rw [hcop] at hd
      exact (by decide : ¬ 2 ∣ (1 : ℕ)) hd
    exact right_base_one_mod_sixteen ha hb hx hxp hy hz heq
  · have hao : a % 2 = 1 := by omega
    by_cases hb : b % 2 = 0
    · exact right_base_one_mod_sixteen hb hao hy hyp hx hz (by simpa [Nat.add_comm] using heq)
    · have hbo : b % 2 = 1 := by omega
      obtain ⟨k, hxe⟩ := hx
      obtain ⟨l, hye⟩ := hy
      have hA : a ^ x ≡ 1 [MOD 16] := by
        rw [hxe, pow_mul]
        simpa using (oddFourth a hao).pow k
      have hB : b ^ y ≡ 1 [MOD 16] := by
        rw [hye, pow_mul]
        simpa using (oddFourth b hbo).pow l
      have hs := hA.add hB
      rw [heq] at hs
      change c ^ z % 16 = 2 at hs
      have hct : c ^ z % 2 = 0 := by omega
      have hce : c % 2 = 0 := by
        by_contra hn
        have hco : c % 2 = 1 := by omega
        rw [Nat.pow_mod, hco, one_pow] at hct
        omega
      have hc8 : c ^ z ≡ 0 [MOD 8] := by
        have hzrep : z = 3 + (z-3) := by omega
        calc
          c ^ z = c ^ 3 * c ^ (z-3) := by conv_lhs => rw [hzrep, pow_add]
          _ ≡ 0 * c ^ (z-3) [MOD 8] := (evenCube c hce).mul (Nat.ModEq.refl _)
          _ = 0 := by simp
      change c ^ z % 8 = 0 at hc8
      omega

#print axioms right_base_one_mod_sixteen
#print axioms coprime_branch_one_mod_sixteen
end ShantiDraconis.WitnessBooks.Beal
