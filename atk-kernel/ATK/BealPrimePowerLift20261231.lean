import ATK.BealDyadicSumRamification20261231

namespace ATK.BealPrimePowerLift
open ATK.BealFermatDescent ATK.BealOddPrimeFactor ATK.BealDyadicSumRamification

/-- Exact multiplication of the first-order residual, preserving its
power of l and its full natural quotient at each iteration. -/
theorem power_lift_exact (l s k : ℕ) (hl : 1<l)
    (hs : ∃ t : ℕ, s=1+l*t) :
    ∃ t : ℕ, s^(l^k)=1+l^(k+1)*t := by
  induction k with
  | zero =>
    obtain ⟨t,ht⟩ := hs
    exact ⟨t,by simpa using ht⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    let a := s^(l^k)
    let d := l^(k+1)*t
    have ha : a=1+d := ht
    have hd : l∣d := dvd_mul_of_dvd_left (dvd_pow_self l (by omega)) _
    have hm : a ≡ 1 [MOD l] := by
      rw [ha,Nat.ModEq,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp hd,add_zero,Nat.mod_mod]
    have hG := geometricDifference_mod hm (l-1)
    rw [show l-1+1=l by omega,one_pow,mul_one] at hG
    have hGd : l∣geometricDifference 1 a l := by
      rw [Nat.dvd_iff_mod_eq_zero]
      change geometricDifference 1 a l%l=l%l at hG
      simpa using hG
    obtain ⟨u,hu⟩ := hGd
    have hfac := geometricDifference_factor ha l
    refine ⟨t*u,?_⟩
    rw [pow_succ l k,pow_mul]
    change a^l=1+l^(k+1+1)*(t*u)
    rw [hfac,hu,pow_succ l (k+1)]
    simp only [one_pow]
    dsimp [d]
    ring

theorem prime_power_lift_mod (l s k : ℕ) (hl : 1<l)
    (hs : 0<s) (hm : s ≡ 1 [MOD l]) :
    s^(l^k) ≡ 1 [MOD l^(k+1)] := by
  have hd := (Nat.modEq_iff_dvd' (show 1≤s by omega)).mp hm.symm
  obtain ⟨t,ht⟩ := hd
  obtain ⟨u,hu⟩ := power_lift_exact l s k hl ⟨t,by omega⟩
  symm
  apply (Nat.modEq_iff_dvd' (show 1≤s^(l^k) by rw [hu]; omega)).mpr
  exact ⟨u,by rw [hu]; omega⟩

/-- For p-1 divisible by l-1, the p-th power map on all residues of
prime modulus l is identity, including zero. -/
theorem power_prime_mod_identity {l p a : ℕ} (hl : l.Prime) (hp : 0<p)
    (hd : l-1∣p-1) : a^p ≡ a [MOD l] := by
  letI : Fact l.Prime := ⟨hl⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ l).mp
  push_cast
  by_cases hA : (a:ZMod l)=0
  · rw [hA,zero_pow hp.ne']
  · obtain ⟨u,hu⟩ := hd
    rw [show p=(l-1)*u+1 by omega,pow_succ,pow_mul,
      ZMod.pow_card_sub_one_eq_one hA,one_pow,one_mul]

theorem totient_power_mod {l b e j : ℕ} (hl : l.Prime) (hb : b.Coprime l)
    (hd : l^j*(l-1)∣e) : b^e ≡ 1 [MOD l^(j+1)] := by
  have h := Nat.ModEq.pow_totient (hb.pow_right (j+1))
  rw [Nat.totient_prime_pow_succ hl j] at h
  obtain ⟨u,hu⟩ := hd
  rw [hu,pow_mul]
  simpa using h.pow u

/-- Universal prime-power inverse: an exact n-th-power quotient congruence
with n=l^k lifts the repeated exponent p from l(l−1)|p−1 to
l^(k+1)(l−1)|p−1, retaining the full prime-power factor. -/
theorem prime_power_multiplier_inverse {l p b s k : ℕ}
    (hl : l.Prime) (hp : 1≤p) (hb : b.Coprime l) (hs : 0<s)
    (hbase : l*(l-1)∣p-1)
    (h : s^(l^k) ≡ p*b^(p-1) [MOD l^(k+1)]) :
    l^(k+1)*(l-1)∣p-1 := by
  have hl1 : 1<l := hl.one_lt
  have hl_dvd : l∣p-1 := dvd_trans (dvd_mul_right l (l-1)) hbase
  have hm_dvd : l-1∣p-1 := dvd_trans (dvd_mul_left (l-1) l) hbase
  have hpmod : p ≡ 1 [MOD l] := ((Nat.modEq_iff_dvd' hp).mpr hl_dvd).symm
  have hbmod : b^(p-1) ≡ 1 [MOD l] := by
    obtain ⟨u,hu⟩ := hm_dvd
    rw [hu,pow_mul]
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one hl hb).pow u
  have hsmall : l∣l^(k+1) := dvd_pow_self l (by omega)
  have hsm : s^(l^k) ≡ 1 [MOD l] :=
    (Nat.ModEq.of_dvd hsmall h).trans (by simpa using hpmod.mul hbmod)
  have hfrob : s^(l^k) ≡ s [MOD l] := by
    letI : Fact l.Prime := ⟨hl⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ l).mp
    push_cast
    exact ZMod.pow_card_pow (s:ZMod l)
  have hsmod : s ≡ 1 [MOD l] := hfrob.symm.trans hsm
  have hsfull := prime_power_lift_mod l s k hl1 hs hsmod
  have hfull : p*b^(p-1) ≡ 1 [MOD l^(k+1)] := h.symm.trans hsfull
  have hcop : l.Coprime (l-1) :=
    (Nat.coprime_self_sub_right (show 1≤l by omega)).mpr (by simp)
  have hInd : ∀ j : ℕ, j≤k → l^(j+1)*(l-1)∣p-1 := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using hbase
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hEuler := totient_power_mod hl hb hprev
      have hsmall' : l^(j+2)∣l^(k+1) := pow_dvd_pow l (by omega)
      have hpb : p*b^(p-1) ≡ p [MOD l^(j+2)] := by
        simpa using (Nat.ModEq.refl p).mul hEuler
      have hpm : p ≡ 1 [MOD l^(j+2)] :=
        hpb.symm.trans (Nat.ModEq.of_dvd hsmall' hfull)
      have hpdiv := (Nat.modEq_iff_dvd' hp).mp hpm.symm
      exact (hcop.pow_left (j+2)).mul_dvd_of_dvd_of_dvd hpdiv hm_dvd
  exact hInd k (by omega)

/-- The modulus required by the lift fits into the l^k singleton
exponent for all primes l and k≥1. -/
theorem successor_le_prime_power (l k : ℕ) (hl : 1<l) (hk : 0<k) :
    k+1≤l^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 0<k
    · have hi := ih h
      rw [pow_succ]
      have hm := Nat.mul_le_mul_left (l^k) (show 2≤l by omega)
      omega
    · have hz : k=0 := by omega
      subst k
      simpa using (show 2≤l by omega)

#print axioms power_lift_exact
#print axioms prime_power_lift_mod
#print axioms power_prime_mod_identity
#print axioms totient_power_mod
#print axioms prime_power_multiplier_inverse
#print axioms successor_le_prime_power
end ATK.BealPrimePowerLift
