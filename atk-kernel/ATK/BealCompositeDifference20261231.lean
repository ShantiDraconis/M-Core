import ATK.BealPowerGapBounds20261231

namespace ATK.BealCompositeDifference
open ATK.BealFermatDescent ATK.BealPowerGapBounds

theorem prime_eq_of_dvd_power {l p k : ℕ} (hl : l.Prime) (hp : p.Prime)
    (hd : l ∣ p^k) : l=p := by
  exact ((Nat.dvd_prime hp).mp (hl.dvd_of_dvd_pow hd)).resolve_left hl.ne_one

/-- A primitive prime-power contribution cannot occupy both nontrivial
factors of a power difference unless the common order contains its prime.
No primality restriction is imposed on the common order itself. -/
theorem difference_prime_power_separation {p s x B C n : ℕ}
    (hp : p.Prime) (hs : 0<s) (hB : 0<B) (hn : 0<n)
    (hcop : (p^s).Coprime B) (hpn : ¬p∣n+1)
    (he : (p^s)^x+B^(n+1)=C^(n+1)) : C=B+1 := by
  obtain ⟨d,hd,hC,_,_⟩ := common_order_solution_bounds
      (a:=p^s) (b:=B) (c:=C) (x:=x) (u:=1) (v:=1) (n:=n)
      (pow_pos hp.pos _) (by simpa only [mul_one] using he)
  simp only [pow_one] at hC
  let Q := geometricDifference B C (n+1)
  have hfac : p^(s*x)=d*Q := by
    have h := geometricDifference_factor hC (n+1)
    rw [pow_mul]
    dsimp [Q]
    omega
  have hQle := (quotient_endpoint_bounds B C n (by omega)).1
  have hQ : 1<Q := by
    have h1 : 1≤B^n := pow_pos hB _
    have h2 := Nat.mul_le_mul_left (n+1) h1
    dsimp [Q]
    omega
  by_contra! hneq
  have hd1 : d≠1 := by intro h; apply hneq; omega
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd hd1
  obtain ⟨r,hr,hrQ⟩ := Nat.exists_prime_and_dvd (show Q≠1 by omega)
  have hlp : l=p := prime_eq_of_dvd_power hl hp (by rw [hfac]; exact dvd_mul_of_dvd_left hld Q)
  have hrp : r=p := prime_eq_of_dvd_power hr hp (by rw [hfac]; exact dvd_mul_of_dvd_right hrQ d)
  have hpd : p∣d := hlp ▸ hld
  have hpQ : p∣Q := hrp ▸ hrQ
  have hmod : C ≡ B [MOD p] := by
    rw [hC,Nat.ModEq,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp hpd,add_zero,Nat.mod_mod]
  have hg := geometricDifference_mod hmod n
  have hpProd : p∣(n+1)*B^n := by
    rw [Nat.dvd_iff_mod_eq_zero] at hpQ ⊢
    change Q%p=((n+1)*B^n)%p at hg
    exact hg.symm.trans hpQ
  have hpB := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hpProd).resolve_left hpn)
  have hps : p ∣ p^s := dvd_pow_self _ (by omega)
  have hgcd := Nat.dvd_gcd hps hpB
  rw [hcop.gcd_eq_one] at hgcd
  exact hp.not_dvd_one hgcd

/-- For a composite shared exponent m*t, if the prime-power base does not
contain m as a prime divisor, even the unit separation is impossible.
This excludes arbitrary shared orders, not only dyadic powers. -/
theorem no_prime_power_composite_common_order {p s x b c u v n t : ℕ}
    (hp : p.Prime) (hs : 0<s) (hb : 0<b) (hn : 0<n) (ht : 2≤t)
    (hcop : (p^s).Coprime b) (hpn : ¬p∣n+1)
    (he : (p^s)^x+b^((n+1)*(t*u))=c^((n+1)*(t*v))) : False := by
  let B := b^u
  let C := c^v
  have hEq : (p^s)^x+(B^t)^(n+1)=(C^t)^(n+1) := by
    dsimp [B,C]
    simp only [←pow_mul] at he ⊢
    rw [show (u*t)*(n+1)=(n+1)*(t*u) by ring,
        show (v*t)*(n+1)=(n+1)*(t*v) by ring]
    exact he
  have hGap := difference_prime_power_separation hp hs (pow_pos (pow_pos hb _) _) hn
    ((hcop.pow_right u).pow_right t) hpn hEq
  change C^t=B^t+1 at hGap
  have hBC : B<C := by
    by_contra! h
    have := Nat.pow_le_pow_left h t
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have hB : 0<B := pow_pos hb _
  let d := C-B
  have hCd : C=B+d := by dsimp [d]; omega
  have hD : 1≤d := by dsimp [d]; omega
  have hlo := (difference_endpoint_bounds hCd k).1
  have hpow : 1≤B^k := pow_pos hB _
  have hmul := Nat.mul_le_mul_left (k+1) hpow
  have hmul' := Nat.mul_le_mul_right ((k+1)*B^k) hD
  rw [one_mul] at hmul'
  rw [hk] at hGap
  change C^(k+1)=B^(k+1)+1 at hGap
  have hk2 : 2≤k+1 := by omega
  omega

/-- Necessary global restriction of the isolated prime-power contribution.
The two orientations retain independent exponents. -/
def CompositePrimePowerRestriction (a b c x y z : ℕ) : Prop :=
  (∀ p s n t u v : ℕ, p.Prime → 0<s → 0<n → 2≤t → a=p^s →
    y=(n+1)*(t*u) → z=(n+1)*(t*v) → p∣n+1) ∧
  (∀ p s n t u v : ℕ, p.Prime → 0<s → 0<n → 2≤t → b=p^s →
    x=(n+1)*(t*u) → z=(n+1)*(t*v) → p∣n+1)

theorem composite_prime_power_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hcop : a.Coprime b) (he : a^x+b^y=c^z) :
    CompositePrimePowerRestriction a b c x y z := by
  constructor
  · intro p s n t u v hp hs hn ht hA hY hZ
    by_contra hpn
    rw [hA,hY,hZ] at he
    rw [hA] at hcop
    exact no_prime_power_composite_common_order hp hs hb hn ht hcop hpn he
  · intro p s n t u v hp hs hn ht hB hX hZ
    by_contra hpn
    rw [hB,hX,hZ,add_comm] at he
    rw [hB] at hcop
    exact no_prime_power_composite_common_order hp hs ha hn ht hcop.symm hpn he

/-- A composite common order having an odd prime factor is incompatible
with an isolated primitive prime-power base, irrespective of that prime.
The existing exact cyclotomic channel eliminates the ramified case. -/
theorem no_odd_prime_composite_order {p q s x b c u v t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hodd : Odd q) (hs : 0<s) (hx : 0<x)
    (hb : 0<b) (ht : 2≤t) (hcop : (p^s).Coprime b)
    (he : (p^s)^x+b^(q*(t*u))=c^(q*(t*v))) : False := by
  have hEq : (p^s)^x+(b^(t*u))^q=(c^(t*v))^q := by
    simp only [←pow_mul] at he ⊢
    rw [mul_comm (t*u) q,mul_comm (t*v) q]
    exact he
  have hPower : (p^s)^x+(b^(t*u))^(q^(0+1))=(c^(t*v))^(q^(0+1)) := by
    simpa using hEq
  obtain ⟨l,hl,hla,_,hlq⟩ :=
    ATK.BealPrimePowerChannel.difference_prime_power_support hq hodd hx
      (pow_pos hp.pos _) (pow_pos hb _) (hcop.pow_right (t*u)) hPower
  have hlp := prime_eq_of_dvd_power hl hp hla
  have hpq : p≠q := hlp ▸ hlq
  have hpn : ¬p∣q := by
    intro h
    exact hpq (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  have hn0 : 0<n := by have := hq.two_le; omega
  rw [hn] at he hpn
  exact no_prime_power_composite_common_order hp hs hb hn0 ht hcop hpn he

/-- The dyadic composite case 4 is also excluded for a prime-power base.
For p=2, the exact fourth-power quotient has an odd prime divisor. -/
theorem no_prime_power_four_common_order {p s x b c u v : ℕ}
    (hp : p.Prime) (hs : 0<s) (hx : 0<x) (hb : 0<b)
    (hcop : (p^s).Coprime b) (he : (p^s)^x+b^(4*u)=c^(4*v)) : False := by
  by_cases h2 : p=2
  · let B := b^u
    let C := c^v
    have hEq : (p^s)^x+B^(2^2)=C^(2^2) := by
      dsimp [B,C]
      simp only [←pow_mul] at he ⊢
      change p^(s*x)+b^(u*4)=c^(v*4)
      rw [mul_comm u 4,mul_comm v 4]
      exact he
    obtain ⟨l,hl,hl2,hla,_,_⟩ :=
      ATK.BealTwoAdicDifference.difference_dyadic_layer (pow_pos hp.pos _)
        (pow_pos hb u) hx (hcop.pow_right u) (j:=0) (K:=2) (by decide) hEq
    have hlp := prime_eq_of_dvd_power hl hp hla
    omega
  · have hpn : ¬p∣1+1 := by
      intro h
      exact h2 (((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h).resolve_left hp.ne_one)
    exact no_prime_power_composite_common_order hp hs hb (n:=1) (t:=2)
      (by decide) (by decide) hcop hpn (by simpa only [Nat.reduceAdd, ←Nat.mul_assoc] using he)

/-- Any composite common order is excluded for an isolated prime power. -/
theorem no_prime_power_any_composite_order {p s x b c u v m t : ℕ}
    (hp : p.Prime) (hs : 0<s) (hx : 0<x) (hb : 0<b)
    (hm : 2 ≤ m) (ht : 2≤t) (hcop : (p^s).Coprime b)
    (he : (p^s)^x+b^((m*t)*u)=c^((m*t)*v)) : False := by
  obtain ⟨q,hq,⟨k,hk⟩⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
  rw [hk] at he
  have hk0 : 0<k := by
    by_contra! h
    have hh : k=0 := by omega
    rw [hh,mul_zero] at hk
    omega
  rcases hq.eq_two_or_odd' with hq2 | hodd
  · rw [hq2] at he
    obtain ⟨l,hl,⟨j,hj⟩⟩ := Nat.exists_prime_and_dvd (show t≠1 by omega)
    rw [hj] at he
    have hj0 : 0<j := by
      by_contra! h
      have hh : j=0 := by omega
      rw [hh,mul_zero] at hj
      omega
    rcases hl.eq_two_or_odd' with hl2 | hoddl
    · rw [hl2] at he
      have hEq : (p^s)^x+b^(4*(k*j*u))=c^(4*(k*j*v)) := by
        rw [show ((2*k)*(2*j))*u=4*(k*j*u) by ring,
            show ((2*k)*(2*j))*v=4*(k*j*v) by ring] at he
        exact he
      exact no_prime_power_four_common_order hp hs hx hb hcop hEq
    · have hEq : (p^s)^x+b^(l*((2*k*j)*u))=c^(l*((2*k*j)*v)) := by
        rw [show ((2*k)*(l*j))*u=l*((2*k*j)*u) by ring,
            show ((2*k)*(l*j))*v=l*((2*k*j)*v) by ring] at he
        exact he
      have hK : 2≤2*k*j := by
        nlinarith [Nat.mul_le_mul (show 1≤k by omega) (show 1≤j by omega)]
      exact no_odd_prime_composite_order hp hl hoddl hs hx hb hK hcop hEq
  · have hEq : (p^s)^x+b^(q*((k*t)*u))=c^(q*((k*t)*v)) := by
      rw [show ((q*k)*t)*u=q*((k*t)*u) by ring,
          show ((q*k)*t)*v=q*((k*t)*v) by ring] at he
      exact he
    exact no_odd_prime_composite_order hp hq hodd hs hx hb
      (by nlinarith [Nat.mul_le_mul (show 1≤k by omega) ht]) hcop hEq

/-- Exact prime-order conclusion: in a primitive positive solution with an
isolated prime-power base, the gcd of the other two positive exponents
is either one or prime. -/
theorem prime_power_common_gcd {p s x b c y z : ℕ}
    (hp : p.Prime) (hs : 0<s) (hx : 0<x) (hb : 0<b) (hy : 0<y)
    (hcop : (p^s).Coprime b) (he : (p^s)^x+b^y=c^z) :
    Nat.gcd y z=1 ∨ (Nat.gcd y z).Prime := by
  let g := Nat.gcd y z
  change g=1 ∨ g.Prime
  by_cases h1 : g=1
  · exact Or.inl h1
  by_cases hP : g.Prime
  · exact Or.inr hP
  exfalso
  obtain ⟨m,hm,⟨t,ht⟩⟩ := Nat.exists_prime_and_dvd h1
  have hg0 : 0<g := Nat.gcd_pos_of_pos_left z hy
  have ht2 : 2≤t := by
    by_contra! h
    have hT : t=0 ∨ t=1 := by omega
    rcases hT with hT|hT
    · rw [hT,mul_zero] at ht
      omega
    · rw [hT,mul_one] at ht
      apply hP
      rw [ht]
      exact hm
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left y z
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right y z
  change y=g*u at hu
  change z=g*v at hv
  rw [ht] at hu hv
  rw [hu,hv] at he
  exact no_prime_power_any_composite_order hp hs hx hb hm.two_le ht2 hcop he

def PrimePowerCommonGcdRestriction (a b x y z : ℕ) : Prop :=
  (∀ p s : ℕ, p.Prime → 0<s → a=p^s → Nat.gcd y z=1 ∨ (Nat.gcd y z).Prime) ∧
  (∀ p s : ℕ, p.Prime → 0<s → b=p^s → Nat.gcd x z=1 ∨ (Nat.gcd x z).Prime)

theorem prime_power_common_gcd_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hx : 0<x) (hy : 0<y) (hcop : a.Coprime b)
    (he : a^x+b^y=c^z) : PrimePowerCommonGcdRestriction a b x y z := by
  constructor
  · intro p s hp hs hA
    rw [hA] at hcop he
    exact prime_power_common_gcd hp hs hx hb hy hcop he
  · intro p s hp hs hB
    rw [hB] at hcop he
    exact prime_power_common_gcd hp hs hy ha hx hcop.symm (by simpa [add_comm] using he)

#print axioms prime_eq_of_dvd_power
#print axioms difference_prime_power_separation
#print axioms no_prime_power_composite_common_order
#print axioms composite_prime_power_restriction_of_solution
#print axioms no_odd_prime_composite_order
#print axioms no_prime_power_four_common_order
#print axioms no_prime_power_any_composite_order
#print axioms prime_power_common_gcd
#print axioms prime_power_common_gcd_restriction_of_solution
end ATK.BealCompositeDifference
