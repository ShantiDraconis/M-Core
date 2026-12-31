import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ATK.BealOddDyadicBootstrap

/-- Exact integer remainder bound behind the dyadic unit group:
for odd b and every k≥0, b^(2^(k+1)) = 1 + 2^(k+3)t.
The natural witness t preserves the exact arithmetic value, including
the boundary b=1. -/
theorem odd_two_power_exact (b : ℕ) (hb : Odd b) (k : ℕ) :
    ∃ t : ℕ, b^(2^(k+1)) = 1+2^(k+3)*t := by
  induction k with
  | zero =>
    obtain ⟨u,hu⟩ := hb
    have hd : 2∣u*(u+1) := by
      by_cases h : 2∣u
      · exact dvd_mul_of_dvd_left h _
      · have h' : 2∣u+1 := by
          rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
          omega
        exact dvd_mul_of_dvd_right h' _
    obtain ⟨v,hv⟩ := hd
    refine ⟨v,?_⟩
    change b^2=1+8*v
    rw [hu]
    calc (2*u+1)^2 = 1+4*(u*(u+1)) := by ring
      _ = 1+8*v := by rw [hv]; ring
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u+2^(k+2)*u^2,?_⟩
    change b^(2^(k+1+1))=1+2^(k+3+1)*(u+2^(k+2)*u^2)
    rw [pow_succ 2 (k+1),pow_mul,hu,pow_succ 2 (k+3)]
    have h : 2^(k+3) = 2^(k+2)*2 := by rw [pow_succ]
    rw [h]
    ring

theorem odd_two_power_mod (b : ℕ) (hb : Odd b) (k : ℕ) :
    b^(2^(k+1)) ≡ 1 [MOD 2^(k+3)] := by
  obtain ⟨t,ht⟩ := odd_two_power_exact b hb k
  symm
  apply (Nat.modEq_iff_dvd' (show 1≤b^(2^(k+1)) by rw [ht]; omega)).mpr
  exact ⟨t,by rw [ht]; omega⟩

theorem odd_pow_mod_of_dvd {b n k : ℕ} (hb : Odd b)
    (hd : 2^(k+1)∣n) : b^n ≡ 1 [MOD 2^(k+3)] := by
  obtain ⟨u,hu⟩ := hd
  rw [hu,pow_mul]
  simpa using (odd_two_power_mod b hb k).pow u

/-- Universal inverse law: no odd parameter p distinct from 1 modulo
2^(k+2) can satisfy the signed ratio residue equation
p*b^(p−1) ≡ 1 there, for arbitrary odd b. -/
theorem odd_multiplier_dyadic_inverse {p b k : ℕ}
    (hp : Odd p) (hb : Odd b)
    (h : p*b^(p-1) ≡ 1 [MOD 2^(k+2)]) : 2^(k+2)∣p-1 := by
  obtain ⟨u,hu⟩ := hp
  have hp1 : 1≤p := by omega
  have hbase : 2∣p-1 := ⟨u,by omega⟩
  have hInd : ∀ j : ℕ, j≤k+1 → 2^(j+1)∣p-1 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact hbase
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hbpow := odd_pow_mod_of_dvd hb hprev
      have hsmall : 2^(j+2)∣2^(k+2) := pow_dvd_pow 2 (by omega)
      have hsmall' : 2^(j+2)∣2^(j+3) := pow_dvd_pow 2 (by omega)
      have hmul : p*b^(p-1) ≡ p [MOD 2^(j+2)] := by
        simpa using (Nat.ModEq.refl p).mul (Nat.ModEq.of_dvd hsmall' hbpow)
      have hpmod := hmul.symm.trans (Nat.ModEq.of_dvd hsmall h)
      exact (Nat.modEq_iff_dvd' hp1).mp hpmod.symm
  exact hInd (k+1) (by omega)

#print axioms odd_two_power_exact
#print axioms odd_two_power_mod
#print axioms odd_pow_mod_of_dvd
#print axioms odd_multiplier_dyadic_inverse
end ATK.BealOddDyadicBootstrap
