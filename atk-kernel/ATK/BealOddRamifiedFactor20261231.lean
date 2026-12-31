import ATK.BealPowerGapBounds20261231
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factors

/-! For an actual odd-prime power difference, ramification at the order
does not prevent a fresh prime divisor: LTE gives valuation exactly one
for the quotient at the ramified order, and the quotient is larger than
that order. All other common primes are excluded by the exact quotient
congruence. This attacks the ramified branch left open in round 530. -/
namespace ATK.BealOddRamifiedFactor
open ATK.BealFermatDescent ATK.BealPowerGapBounds

theorem common_prime_is_order {B C d p r : ℕ}
    (hC : C = B+d) (hcop : d.Coprime B) (hp : p.Prime)
    (hr : r.Prime) (hrd : r∣d) (hrQ : r∣geometricDifference B C p) :
    r=p := by
  have hmod : C ≡ B [MOD r] := by
    rw [hC,Nat.ModEq,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp hrd,add_zero,Nat.mod_mod]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hk' : p=k+1 := hk
  have hg := geometricDifference_mod hmod k
  rw [←hk'] at hg
  have hrp : r∣p*B^k := by
    rw [Nat.dvd_iff_mod_eq_zero] at hrQ ⊢
    change geometricDifference B C p%r = (p*B^k)%r at hg
    exact hg.symm.trans hrQ
  rcases hr.dvd_mul.mp hrp with h | h
  · exact (Nat.dvd_prime hp).mp h |>.resolve_left hr.ne_one
  · have hd := Nat.dvd_gcd hrd (hr.dvd_of_dvd_pow h)
    rw [hcop.gcd_eq_one] at hd
    exact False.elim (hr.not_dvd_one hd)

theorem odd_prime_quotient_gt_order {B C p : ℕ}
    (hB : 2 ≤ B) (hBC : B<C) (hp : p.Prime) :
    p < geometricDifference B C p := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hk' : p=k+1 := hk
  have hp2 := hp.two_le
  have hk0 : k ≠ 0 := by omega
  have hpow : 1 < B^k := Nat.one_lt_pow hk0 (by omega)
  have hmul := Nat.mul_lt_mul_of_pos_left hpow hp.pos
  have hl := (quotient_endpoint_bounds B C k hBC.le).1
  rw [←hk'] at hl
  simpa using lt_of_lt_of_le hmul hl

theorem ramified_odd_quotient_valuation {B C d p : ℕ}
    (hB : 2 ≤ B) (hd : 0<d) (hC : C=B+d) (hcop : d.Coprime B)
    (hp : p.Prime) (hodd : Odd p) (hpd : p∣d) :
    padicValNat p (geometricDifference B C p)=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hBC : B<C := by omega
  have hpB : ¬p∣B := by
    intro h
    have hg := Nat.dvd_gcd hpd h
    rw [hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hpC : ¬p∣C := by
    intro h
    have hb := Nat.dvd_sub h hpd
    have he : C-d=B := by omega
    exact hpB (he ▸ hb)
  have hsub : C-B=d := by omega
  have hfactor : C^p-B^p=d*geometricDifference B C p := by
    have h := geometricDifference_factor hC p
    omega
  have hQ := odd_prime_quotient_gt_order hB hBC hp
  have hval := padicValNat.pow_sub_pow hodd hBC (hsub.symm ▸ hpd) hpC hp.ne_zero
  rw [hfactor,hsub,padicValNat.mul hd.ne' (by omega),padicValNat_self] at hval
  omega

/-- A fresh prime is obtained even when the odd common prime divides
the difference. This does not require coprimality between base and order. -/
theorem odd_prime_fresh_divisor {B C d p : ℕ}
    (hB : 2 ≤ B) (hd : 0<d) (hC : C=B+d) (hcop : d.Coprime B)
    (hp : p.Prime) (hodd : Odd p) :
    ∃ r : ℕ, r.Prime ∧ r∣geometricDifference B C p ∧ ¬r∣d := by
  have hBC : B<C := by omega
  let Q := geometricDifference B C p
  have hQ : p<Q := odd_prime_quotient_gt_order hB hBC hp
  have hp2 := hp.two_le
  by_contra! hn
  have huniq : ∀ {r}, r.Prime → r∣Q → r=p := fun hr hrQ =>
    common_prime_is_order hC hcop hp hr (hn _ hr hrQ) hrQ
  have hqpow := Nat.eq_prime_pow_of_unique_prime_dvd (show Q≠0 by omega) huniq
  obtain ⟨r,hr,hrQ⟩ := Nat.exists_prime_and_dvd (show Q≠1 by omega)
  have hrp := huniq hr hrQ
  have hpd : p∣d := hrp ▸ hn r hr hrQ
  have hv := ramified_odd_quotient_valuation hB hd hC hcop hp hodd hpd
  letI : Fact p.Prime := ⟨hp⟩
  change padicValNat p Q = 1 at hv
  rw [hqpow,padicValNat.prime_pow] at hv
  have h : Q=p := by rw [hqpow,hv,pow_one]
  omega

#print axioms common_prime_is_order
#print axioms odd_prime_quotient_gt_order
#print axioms ramified_odd_quotient_valuation
#print axioms odd_prime_fresh_divisor
end ATK.BealOddRamifiedFactor
