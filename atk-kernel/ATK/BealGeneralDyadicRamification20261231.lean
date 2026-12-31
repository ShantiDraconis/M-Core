import ATK.BealOddPrimeFactor20261231
import ATK.BealOddDyadicBootstrap20261231

namespace ATK.BealGeneralDyadicRamification
open ATK.BealFermatDescent ATK.BealOddPrimeFactor ATK.BealOddDyadicBootstrap

/-- The isolated even base has sufficiently many powers of 2 to retain
the complete dyadic congruence depth, not just parity. -/
theorem two_power_ge_add_two (k : ℕ) (hk : 2≤k) : k+2≤2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 2≤k
    · have hi := ih h
      rw [pow_succ]
      omega
    · have he : k=1 := by omega
      subst k
      decide

/-- Actual primitive difference equation, with the isolated even base
raised to any dyadic exponent 2^k, k≥2. In the unramified branch the
repeated odd exponent prime must be 1 modulo 2^(k+2). -/
theorem dyadic_unramified_prime_congruence
    {a b c p k : ℕ} (ha : 0<a) (hb : 0<b)
    (hp : p.Prime) (hpo : Odd p) (hk : 2≤k)
    (ha2 : a%2=0) (hab : a.Coprime b) (hpa : ¬p∣a)
    (he : a^(2^k)+b^p=c^p) :
    2^(k+2)∣p-1 := by
  have hq : 0<2^k := pow_pos (by decide) _
  have hp2 : p%2=1 := by
    have h := hpo.not_two_dvd_nat
    rw [Nat.dvd_iff_mod_eq_zero] at h
    omega
  have hb2 : b%2=1 := by
    by_contra hn
    have h2b : 2∣b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h2a : 2∣a := Nat.dvd_iff_mod_eq_zero.mpr ha2
    have hg := Nat.dvd_gcd h2a h2b
    rw [hab.gcd_eq_one] at hg
    norm_num at hg
  have hc2 : c%2=1 := by
    have hh := congrArg (fun n : ℕ => n%2) he
    rw [Nat.add_mod,Nat.pow_mod a (2^k),Nat.pow_mod b p,Nat.pow_mod c p,ha2,hb2] at hh
    by_contra hn
    have hc0 : c%2=0 := by omega
    rw [hc0,zero_pow hp.ne_zero,zero_pow hq.ne'] at hh
    norm_num at hh
  obtain ⟨r,s,_,_,_,hc,hG,_⟩ :=
    difference_unramified_split hp hq.ne' ha hb hab hpa he
  have hr2 : r%2=0 := by
    have hh := congrArg (fun n : ℕ => n%2) hc
    rw [hc2,Nat.add_mod,Nat.pow_mod r (2^k),hb2] at hh
    by_contra hn
    have hr1 : r%2=1 := by omega
    rw [hr1,one_pow] at hh
    norm_num at hh
  obtain ⟨u,hu⟩ := Nat.dvd_iff_mod_eq_zero.mpr hr2
  have hrd : 2^(k+2)∣r^(2^k) := by
    rw [hu,mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (two_power_ge_add_two k hk)) _
  have hcb : c ≡ b [MOD 2^(k+2)] := by
    rw [hc,Nat.ModEq,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp hrd,add_zero,Nat.mod_mod]
  have hpSucc : p-1+1=p := by have := hp.one_lt; omega
  have hGmod := geometricDifference_mod hcb (p-1)
  rw [hpSucc] at hGmod
  have hsmall : 2∣2^(k+2) := dvd_pow_self 2 (by omega)
  have hG2 := Nat.ModEq.of_dvd hsmall hGmod
  have hs2 : s%2=1 := by
    by_contra hn
    have hs0 : s%2=0 := by omega
    change geometricDifference b c p%2=(p*b^(p-1))%2 at hG2
    rw [hG,Nat.pow_mod s (2^k),hs0,zero_pow hq.ne',Nat.zero_mod,
      Nat.mul_mod p (b^(p-1)),hp2,Nat.pow_mod b (p-1),hb2,one_pow] at hG2
    norm_num at hG2
  have hbo : Odd b := ⟨b/2,by omega⟩
  have hso : Odd s := ⟨s/2,by omega⟩
  have hsQ := odd_two_power_mod s hso (k-1)
  rw [show k-1+1=k by omega,show k-1+3=k+2 by omega,←hG] at hsQ
  exact odd_multiplier_dyadic_inverse hpo hbo (hGmod.symm.trans hsQ)

/-- Divisibility consequence, all dyadic exponents. -/
theorem dyadic_even_base_prime_forced
    {a b c p k : ℕ} (ha : 0<a) (hb : 0<b)
    (hp : p.Prime) (hpo : Odd p) (hk : 2≤k)
    (hn : ¬2^(k+2)∣p-1)
    (ha2 : a%2=0) (hab : a.Coprime b)
    (he : a^(2^k)+b^p=c^p) : p∣a := by
  by_contra hpa
  exact hn (dyadic_unramified_prime_congruence ha hb hp hpo hk ha2 hab hpa he)

/-- Exact transport to original exponents with a dyadic divisor. -/
theorem divisible_dyadic_signature_forces_prime
    {a b c x y z p k : ℕ} (ha : 0<a) (hb : 0<b)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hp : p.Prime) (hpo : Odd p) (hk : 2≤k)
    (hn : ¬2^(k+2)∣p-1) (haeven : 2∣a)
    (hqx : 2^k∣x) (hpy : p∣y) (hpz : p∣z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) : p∣a := by
  obtain ⟨r,hr⟩ := hqx
  obtain ⟨u,hu⟩ := hpy
  obtain ⟨v,hv⟩ := hpz
  have hr0 : r≠0 := by intro h; rw [h,mul_zero] at hr; omega
  have hA2 : (a^r)%2=0 := by
    rw [Nat.pow_mod,Nat.dvd_iff_mod_eq_zero.mp haeven,zero_pow hr0,Nat.zero_mod]
  have hnew : (a^r)^(2^k)+(b^u)^p=(c^v)^p := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm r (2^k),mul_comm u p,mul_comm v p,←hr,←hu,←hv]
    exact he
  exact hp.dvd_of_dvd_pow (dyadic_even_base_prime_forced
    (pow_pos ha _) (pow_pos hb _) hp hpo hk hn hA2 (Nat.Coprime.pow _ _ hab) hnew)

def DyadicPrimeRamificationRestriction (a b x y z : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime → Odd p → 2≤k → (¬2^(k+2)∣p-1) →
    ((2^k∣x ∧ p∣y ∧ p∣z ∧ 2∣a) → p∣a) ∧
    ((2^k∣y ∧ p∣x ∧ p∣z ∧ 2∣b) → p∣b)

theorem dyadic_prime_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    DyadicPrimeRamificationRestriction a b x y z := by
  intro p k hp hpo hk hn
  constructor
  · rintro ⟨hqx,hpy,hpz,h2⟩
    exact divisible_dyadic_signature_forces_prime ha hb hx hy hz hp hpo hk hn h2 hqx hpy hpz hab he
  · rintro ⟨hqy,hpx,hpz,h2⟩
    exact divisible_dyadic_signature_forces_prime hb ha hy hx hz hp hpo hk hn h2 hqy hpx hpz hab.symm
      (by rw [add_comm]; exact he)

/-- Q4 p≡1 mod16 is the k=2 instance of the unrestricted dyadic
hierarchy. -/
theorem q4_even_fourth_unramified_prime_mod16
    {a b c p : ℕ} (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hpo : Odd p)
    (ha2 : a%2=0) (hab : a.Coprime b) (hpa : ¬p∣a)
    (he : a^4+b^p=c^p) : p%16=1 := by
  have hd : 16∣p-1 := dyadic_unramified_prime_congruence
    (k:=2) ha hb hp hpo (by decide : 2≤2) ha2 hab hpa he
  have hc := (Nat.modEq_iff_dvd' (show 1≤p from hp.one_lt.le)).mpr hd
  change 1%16=p%16 at hc
  omega

theorem even_fourth_base_p5_ramified {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (he : a^4+b^5=c^5) : 5∣a :=
  dyadic_even_base_prime_forced (k:=2) ha hb
    (by decide : Nat.Prime 5) (by decide : Odd (5:ℕ)) (by decide)
    (by decide) ha2 hab he

theorem even_fourth_base_p13_ramified {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha2 : a%2=0) (hab : a.Coprime b)
    (he : a^4+b^13=c^13) : 13∣a :=
  dyadic_even_base_prime_forced (k:=2) ha hb
    (by decide : Nat.Prime 13) (by decide : Odd (13:ℕ)) (by decide)
    (by decide) ha2 hab he

/-- The original Q4 residual consumer, strengthened by the entire
unbounded dyadic hierarchy as an additional necessary condition. -/
def ExclusaoResidualDescidaDyadic : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    DyadicPrimeRamificationRestriction a b x y z → a^x+b^y ≠ c^z

theorem residual_q4_filtered_iff_dyadic :
    ExclusaoResidualDescidaQ4Filtered ↔ ExclusaoResidualDescidaDyadic := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime _
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime he
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hprime
      (dyadic_prime_restriction_of_solution ha hb (by omega) (by omega) (by omega) hab he) he

theorem beal_iff_dyadic_ramification :
    ATK.Conditional.Beal.BealConjecture ↔ ExclusaoResidualDescidaDyadic :=
  beal_iff_q4_filtered.trans residual_q4_filtered_iff_dyadic

theorem beal_classical_iff_dyadic_ramification :
    ATK.Conditional.Beal.BealConjectureClassical ↔ ExclusaoResidualDescidaDyadic :=
  ATK.Conditional.Beal.beal_iff_classical.symm.trans beal_iff_dyadic_ramification

#print axioms two_power_ge_add_two
#print axioms dyadic_unramified_prime_congruence
#print axioms dyadic_even_base_prime_forced
#print axioms divisible_dyadic_signature_forces_prime
#print axioms dyadic_prime_restriction_of_solution
#print axioms q4_even_fourth_unramified_prime_mod16
#print axioms even_fourth_base_p5_ramified
#print axioms even_fourth_base_p13_ramified
#print axioms residual_q4_filtered_iff_dyadic
#print axioms beal_iff_dyadic_ramification
#print axioms beal_classical_iff_dyadic_ramification

end ATK.BealGeneralDyadicRamification
