import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ATK.BealOddPrimePower56

/-- An odd prime-power difference of positive squares is forced to have
consecutive square roots when the lower root is prime-coprime. -/
theorem odd_prime_power_square_gap {p N B C : ℕ}
    (hp : Nat.Prime p) (hp2 : 2 < p) (hB : 0 < B) (hpc : ¬ p ∣ B)
    (h : p^N + B^2 = C^2) : C = B+1 := by
  have hBC : B < C := by
    by_contra hnot
    have hle : C^2 ≤ B^2 := pow_le_pow_left₀ (Nat.zero_le C) (by omega) 2
    have hpos : 0 < p^N := pow_pos hp.pos _
    omega
  have hf : (C-B)*(C+B)=p^N := by
    have h1 := Nat.sq_sub_sq C B
    rw [← h, Nat.add_sub_cancel_right] at h1
    simpa [mul_comm] using h1.symm
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp
    (show C-B ∣ p^N from ⟨C+B,hf.symm⟩)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp
    (show C+B ∣ p^N from ⟨C-B,by rw [← hf,mul_comm]⟩)
  have hij : i < j := by
    have hlt : C-B < C+B := by omega
    rw [hi,hj] at hlt
    exact (pow_right_strictMono₀ hp.one_lt).lt_iff_lt.mp hlt
  have hi0 : i=0 := by
    by_contra hn
    have hD : p ∣ C-B := by rw [hi]; exact dvd_pow_self _ hn
    have hS : p ∣ C+B := by rw [hj]; exact dvd_pow_self _ (by omega)
    have h2 := Nat.dvd_sub hS hD
    have he : C+B-(C-B)=2*B := by omega
    rw [he] at h2
    have hpt : ¬ p ∣ 2 := fun hd => (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd)
    exact (hp.not_dvd_mul hpt hpc) h2
  rw [hi0,pow_zero] at hi
  omega

/-- Distinct positive d-th powers, d≥2, cannot be consecutive. -/
theorem power_gap_ge_two {u v d : ℕ} (hu : 0 < u) (huv : u < v) (hd : 2 ≤ d) :
    u^d + 2 ≤ v^d := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hk,pow_add,pow_add]
  have hsq : u^2 + 2 ≤ v^2 := by nlinarith
  have hku : 1 ≤ u^k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hu.ne')
  have hkmono : u^k ≤ v^k := pow_le_pow_left₀ (Nat.zero_le u) huv.le k
  calc
    u^2*u^k+2 ≤ (u^2+2)*u^k := by rw [add_mul]; omega
    _ ≤ v^2*v^k := Nat.mul_le_mul hsq hkmono

/-- An entire infinite primitive residual family, including odd prime-power bases
and a shared divisor d≥2 of half the other exponents. -/
theorem no_odd_prime_power_shared_even {p l b c x y z d : ℕ}
    (hp : Nat.Prime p) (hp2 : 2 < p) (hl : 0 < l)
    (hb : 0 < b) (hc : 0 < c) (hcop : Nat.Coprime (p^l) b)
    (hd : 2 ≤ d) (hy : 2*d ∣ y) (hz : 2*d ∣ z) :
    (p^l)^x + b^y ≠ c^z := by
  intro he
  obtain ⟨r,rfl⟩ := hy
  obtain ⟨s,rfl⟩ := hz
  have hpb : ¬ p ∣ b := (hp.coprime_iff_not_dvd).mp
    (hcop.coprime_dvd_left (dvd_pow_self p hl.ne'))
  let B := b^(d*r)
  let C := c^(d*s)
  have hB : 0 < B := pow_pos hb _
  have hC : 0 < C := pow_pos hc _
  have hBcop : ¬ p ∣ B := fun h => hpb (hp.dvd_of_dvd_pow h)
  have hsq : p^(l*x)+B^2=C^2 := by
    dsimp [B,C]
    simp only [← pow_mul] at he ⊢
    rwa [show d*r*2=2*d*r by ring,show d*s*2=2*d*s by ring]
  have hcon := odd_prime_power_square_gap hp hp2 hB hBcop hsq
  have hpow : (c^s)^d = (b^r)^d + 1 := by
    change c^(d*s)=b^(d*r)+1 at hcon
    rw [←pow_mul,←pow_mul,mul_comm s d,mul_comm r d]
    exact hcon
  have huv : b^r < c^s := by
    by_contra hn
    have hle := pow_le_pow_left₀ (Nat.zero_le (c^s)) (show c^s ≤ b^r by omega) d
    omega
  have hg := power_gap_ge_two (pow_pos hb r) huv hd
  omega

theorem new_prime_power_family (p l b c x : ℕ) (hp : Nat.Prime p) (hp2 : 2 < p)
    (hl : 0<l) (hb : 0<b) (hc : 0<c) (hcop : Nat.Coprime (p^l) b) :
    (p^l)^x+b^4 ≠ c^4 :=
  no_odd_prime_power_shared_even hp hp2 hl hb hc hcop (d:=2) (by decide) (by decide) (by decide)

#print axioms odd_prime_power_square_gap
#print axioms power_gap_ge_two
#print axioms no_odd_prime_power_shared_even
#print axioms new_prime_power_family
end ATK.BealOddPrimePower56
