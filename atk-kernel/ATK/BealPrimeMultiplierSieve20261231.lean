import ATK.BealThreeInitialProduct20261231
import Mathlib.Tactic.IntervalCases

set_option maxRecDepth 8192
namespace ATK.BealPrimeMultiplierSieve
open ATK.BealSignedSumSpectrum ATK.BealDifferenceLight
open scoped BigOperators

/-- A lower multiplier certificate on the positive odd-order channel.
The certificate is a proof of compositeness of *every* earlier multiplier,
rather than a fitted numerical parameter. -/
def MultiplierCertificate (m K : ℕ) : Prop :=
  ∀ j : ℕ, 0<j → j<K → ¬ Nat.Prime (2*m*j+1)

theorem odd_order_channel_multiplier {m r : ℕ} (hm : 1<m) (ho : Odd m)
    (hr : r.Prime) (hd : m∣r-1) :
    ∃ j : ℕ, 0<j ∧ r=2*m*j+1 := by
  have hrne : r≠2 := by
    intro h
    subst r
    have hd' : m∣1 := by simpa using hd
    exact (by omega : ¬m≤1) (Nat.le_of_dvd (by decide) hd')
  obtain ⟨k,hk⟩ := hr.odd_of_ne_two hrne
  have h2 : 2∣r-1 := ⟨k,by omega⟩
  have hdiv := ho.coprime_two_left.mul_dvd_of_dvd_of_dvd h2 hd
  obtain ⟨j,hj⟩ := hdiv
  have hj0 : 0<j := by
    by_contra h
    have h':j=0 := by omega
    rw [h',mul_zero] at hj
    have := hr.one_lt
    omega
  exact ⟨j,hj0,by have := hr.one_lt; omega⟩

theorem certified_multiplier_floor {m r K : ℕ}
    (hm : 1<m) (ho : Odd m) (hr : r.Prime)
    (hd : m∣r-1) (hK : MultiplierCertificate m K) :
    2*m*K+1 ≤ r := by
  obtain ⟨j,hj,he⟩ := odd_order_channel_multiplier hm ho hr hd
  have hle : K≤j := by
    by_contra! hlt
    apply hK j hj hlt
    rwa [←he]
  rw [he]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left (2*m) hle) 1

/-- A uniform arithmetic sieve: if m = 1 mod 3 and m > 1,
the old candidate 2m+1 is composite. -/
theorem mod_three_multiplier_certificate {m : ℕ}
    (hm : 1<m) (h : m%3=1) : MultiplierCertificate m 2 := by
  intro j hj hj2
  have he : j=1 := by omega
  rw [he,mul_one]
  intro hp
  have hd : 3 ∣ 2*m+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  rcases (Nat.dvd_prime hp).mp hd with h1|h2
  · omega
  · omega

/-- The function below stores exact certified least multipliers for the
listed labels, and a uniform safe sieve for every other label. -/
def multiplierFloor (m : ℕ) : ℕ :=
  if m=19 ∨ m=31 then 5 else
  if m=17 then 3 else
  if m%3=1 ∨ m=25 ∨ m=27 then 2 else 1

theorem multiplierFloor_certified {m : ℕ} (hm : 1<m) :
    MultiplierCertificate m (multiplierFloor m) := by
  unfold multiplierFloor
  split
  next h =>
    rcases h with h|h
    · subst m
      intro j hj hlt
      interval_cases j <;> decide
    · subst m
      intro j hj hlt
      interval_cases j <;> decide
  next =>
    split
    next h =>
      subst m
      intro j hj hlt
      interval_cases j <;> decide
    next =>
      split
      next h =>
        rcases h with h|h|h
        · exact mod_three_multiplier_certificate hm h
        · subst m
          intro j hj hlt
          interval_cases j <;> decide
        · subst m
          intro j hj hlt
          interval_cases j <;> decide
      next =>
        intro j hj hlt
        omega

def sievedFloor (m : ℕ) : ℕ := 2*m*multiplierFloor m+1

theorem sievedFloor_le_prime {m r : ℕ} (hm : 1<m) (ho : Odd m)
    (hr : r.Prime) (hd : m∣r-1) :
    sievedFloor m≤r :=
  certified_multiplier_floor hm ho hr hd (multiplierFloor_certified hm)

theorem old_floor_le_sieved (m : ℕ) : 2*m+1≤sievedFloor m := by
  have h : 1≤multiplierFloor m := by
    unfold multiplierFloor
    split <;> try omega
    split <;> try omega
    split <;> omega
  unfold sievedFloor
  simpa using Nat.add_le_add_right (Nat.mul_le_mul_left (2*m) h) 1

theorem exact_floor_examples :
    sievedFloor 7=29 ∧ sievedFloor 13=53 ∧ sievedFloor 17=103 ∧
    sievedFloor 19=191 ∧ sievedFloor 25=101 ∧ sievedFloor 27=109 ∧
    sievedFloor 31=311 := by decide

theorem actual_signed_initial_certified_floor_bound {A B c z g : ℕ}
    (F : ℕ → ℕ)
    (cert : ∀ m r : ℕ, IsPrimePow m → Odd m → r.Prime → m∣r-1 → F m≤r)
    (hA : 2≤A) (hB : 2≤B) (hc : 0<c) (hz : 0<z) (hg : Odd g)
    (hcop : A.Coprime B) (he : A^g+B^g=c^z) :
    Nat.gcd c (A+B) *
        (∏ i : ↥(signedOddPrimePowerDivisors g), F i.val) ≤ c := by
  classical
  obtain ⟨r,_,hdiv,hr⟩ := actual_all_signed_initial_product hA hB hc hz hg hcop he
  have hpdiv : (∏ i, r i)∣c := dvd_trans (dvd_mul_left _ _) hdiv
  have hcop' : (Nat.gcd c (A+B)).Coprime (∏ i, r i) := by
    apply Nat.coprime_fintype_prod_right_iff.mpr
    intro i
    obtain ⟨hp,_,_,ho⟩ := hr i
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hinit := initial_sum_prime_order_one hp hcop (dvd_trans hd (Nat.gcd_dvd_right c (A+B)))
    letI : Fact (r i).Prime := ⟨hp⟩
    obtain ⟨_,_,hm⟩ := Finset.mem_filter.mp i.property
    exact (ne_of_gt hm.one_lt) (ho.symm.trans hinit)
  have hwhole := hcop'.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left c (A+B)) hpdiv
  apply le_trans (Nat.mul_le_mul_left _ (show (∏ i : ↥(signedOddPrimePowerDivisors g), F i.val) ≤ ∏ i, r i from ?_)) (Nat.le_of_dvd hc hwhole)
  apply Finset.prod_le_prod
  intro i _
  obtain ⟨hp,_,_,ho⟩ := hr i
  obtain ⟨_,hmOdd,hm⟩ := Finset.mem_filter.mp i.property
  letI : Fact (r i).Prime := ⟨hp⟩
  have hn : ((A:ZMod (r i))/(-(B:ZMod (r i))))≠0 := by
    intro h
    rw [h,orderOf_zero] at ho
    have := hm.one_lt
    omega
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  rw [ho] at hd
  exact cert i.val (r i) hm hmOdd hp hd

theorem actual_difference_initial_certified_floor_bound {B C a x g : ℕ}
    (F : ℕ → ℕ)
    (cert : ∀ m r : ℕ, IsPrimePow m → Odd m → r.Prime → m∣r-1 → F m≤r)
    (hB : 2≤B) (hBC : B<C) (ha : 0<a) (hx : 0<x)
    (hcop : a.Coprime B) (hcopBC : B.Coprime C) (he : a^x+B^g=C^g) :
    Nat.gcd a (C-B) *
        (∏ i : ↥(oddPrimePowerDivisors g), F i.val) ≤ a := by
  classical
  obtain ⟨r,_,hdiv,hr⟩ := actual_difference_initial_product hB hBC ha hx hcop hcopBC he
  have hpdiv : (∏ i, r i)∣a := dvd_trans (dvd_mul_left _ _) hdiv
  have hcop' : (Nat.gcd a (C-B)).Coprime (∏ i, r i) := by
    apply Nat.coprime_fintype_prod_right_iff.mpr
    intro i
    obtain ⟨hp,_,_,ho⟩ := hr i
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hinit := initial_difference_prime_order_one hp hBC hcopBC (dvd_trans hd (Nat.gcd_dvd_right a (C-B)))
    letI : Fact (r i).Prime := ⟨hp⟩
    obtain ⟨_,_,hm⟩ := Finset.mem_filter.mp i.property
    exact (ne_of_gt hm.one_lt) (ho.symm.trans hinit)
  have hwhole := hcop'.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left a (C-B)) hpdiv
  apply le_trans (Nat.mul_le_mul_left _ (show (∏ i : ↥(oddPrimePowerDivisors g), F i.val) ≤ ∏ i, r i from ?_)) (Nat.le_of_dvd ha hwhole)
  apply Finset.prod_le_prod
  intro i _
  obtain ⟨hp,_,_,ho⟩ := hr i
  obtain ⟨_,hmOdd,hm⟩ := Finset.mem_filter.mp i.property
  letI : Fact (r i).Prime := ⟨hp⟩
  have hn : ((C:ZMod (r i))/(B:ZMod (r i)))≠0 := by
    intro h
    rw [h,orderOf_zero] at ho
    have := hm.one_lt
    omega
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  rw [ho] at hd
  exact cert i.val (r i) hm hmOdd hp hd

theorem actual_difference_certified_floor_divisor_bound {a b c x y z h : ℕ}
    (F : ℕ → ℕ)
    (cert : ∀ m r : ℕ, IsPrimePow m → Odd m → r.Prime → m∣r-1 → F m≤r)
    (ha : 0<a) (hb : 2≤b) (hx : 0<x) (hy : 0<y)
    (hhy : h∣y) (hhz : h∣z)
    (hab : a.Coprime b) (hbc : b.Coprime c) (he : a^x+b^y=c^z) :
    Nat.gcd a (c^(z/h)-b^(y/h)) *
        (∏ i : ↥(oddPrimePowerDivisors h), F i.val) ≤ a := by
  have hu : 0 < y/h := by
    apply Nat.pos_of_ne_zero
    intro hh
    have he := Nat.div_mul_cancel hhy
    rw [hh,zero_mul] at he
    omega
  have hEq : a^x+(b^(y/h))^h=(c^(z/h))^h := by
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel hhy,Nat.div_mul_cancel hhz]
    exact he
  have hB : 2≤b^(y/h) := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤y/h by omega))
  have hBC : b^(y/h)<c^(z/h) := by
    by_contra! hh
    have hle := Nat.pow_le_pow_left hh h
    have hpos := pow_pos ha x
    omega
  exact actual_difference_initial_certified_floor_bound F cert hB hBC ha hx (hab.pow_right _) ((hbc.pow_left _).pow_right _) hEq

theorem actual_three_initial_certified_floor_product
    {a b c x y z g h k : ℕ}
    (F : ℕ → ℕ)
    (cert : ∀ m r : ℕ, IsPrimePow m → Odd m → r.Prime → m∣r-1 → F m≤r)
    (ha : 2≤a) (hb : 2≤b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hg : Odd g) (hgx : g∣x) (hgy : g∣y)
    (hhy : h∣y) (hhz : h∣z) (hkx : k∣x) (hkz : k∣z)
    (he : a^x+b^y=c^z) :
    (Nat.gcd a (c^(z/h)-b^(y/h)) *
        (∏ i : ↥(oddPrimePowerDivisors h), F i.val)) *
    (Nat.gcd b (c^(z/k)-a^(x/k)) *
        (∏ i : ↥(oddPrimePowerDivisors k), F i.val)) *
    (Nat.gcd c (a^(x/g)+b^(y/g)) *
        (∏ i : ↥(signedOddPrimePowerDivisors g), F i.val)) ≤ a*b*c := by
  have hf := actual_difference_certified_floor_divisor_bound F cert (show 0<a by omega) hb hx hy hhy hhz hab hbc he
  have hs := actual_difference_certified_floor_divisor_bound F cert (show 0<b by omega) ha hy hx hkx hkz hab.symm hac
    (show b^y+a^x=c^z by rw [add_comm]; exact he)
  have hu : 0 < x/g := by
    apply Nat.pos_of_ne_zero
    intro hh
    have he := Nat.div_mul_cancel hgx
    rw [hh,zero_mul] at he
    omega
  have hv : 0 < y/g := by
    apply Nat.pos_of_ne_zero
    intro hh
    have he := Nat.div_mul_cancel hgy
    rw [hh,zero_mul] at he
    omega
  have hEq : (a^(x/g))^g+(b^(y/g))^g=c^z := by
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel hgx,Nat.div_mul_cancel hgy]
    exact he
  have hA : 2≤a^(x/g) := ha.trans (by simpa using Nat.pow_le_pow_right (show 0<a by omega) (show 1≤x/g by omega))
  have hB : 2≤b^(y/g) := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤y/g by omega))
  have ht := actual_signed_initial_certified_floor_bound F cert hA hB hc hz hg ((hab.pow_left _).pow_right _) hEq
  exact Nat.mul_le_mul (Nat.mul_le_mul hf hs) ht



theorem actual_signed_initial_sieved_gcd_bound {A B c z g : ℕ}
    (hA : 2≤A) (hB : 2≤B) (hc : 0<c) (hz : 0<z) (hg : Odd g)
    (hcop : A.Coprime B) (he : A^g+B^g=c^z) :
    Nat.gcd c (A+B) *
        (∏ i : ↥(signedOddPrimePowerDivisors g), sievedFloor i.val) ≤ c :=
  actual_signed_initial_certified_floor_bound sievedFloor (fun _ _ hm => sievedFloor_le_prime hm.one_lt) hA hB hc hz hg hcop he

theorem actual_difference_initial_sieved_gcd_bound {B C a x g : ℕ}
    (hB : 2≤B) (hBC : B<C) (ha : 0<a) (hx : 0<x)
    (hcop : a.Coprime B) (hcopBC : B.Coprime C) (he : a^x+B^g=C^g) :
    Nat.gcd a (C-B) *
        (∏ i : ↥(oddPrimePowerDivisors g), sievedFloor i.val) ≤ a :=
  actual_difference_initial_certified_floor_bound sievedFloor (fun _ _ hm => sievedFloor_le_prime hm.one_lt) hB hBC ha hx hcop hcopBC he

theorem actual_difference_sieved_gcd_divisor_bound {a b c x y z h : ℕ}
    (ha : 0<a) (hb : 2≤b) (hx : 0<x) (hy : 0<y)
    (hhy : h∣y) (hhz : h∣z)
    (hab : a.Coprime b) (hbc : b.Coprime c) (he : a^x+b^y=c^z) :
    Nat.gcd a (c^(z/h)-b^(y/h)) *
        (∏ i : ↥(oddPrimePowerDivisors h), sievedFloor i.val) ≤ a :=
  actual_difference_certified_floor_divisor_bound sievedFloor (fun _ _ hm => sievedFloor_le_prime hm.one_lt) ha hb hx hy hhy hhz hab hbc he

theorem actual_three_initial_sieved_product
    {a b c x y z g h k : ℕ}
    (ha : 2≤a) (hb : 2≤b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hg : Odd g) (hgx : g∣x) (hgy : g∣y)
    (hhy : h∣y) (hhz : h∣z) (hkx : k∣x) (hkz : k∣z)
    (he : a^x+b^y=c^z) :
    (Nat.gcd a (c^(z/h)-b^(y/h)) *
        (∏ i : ↥(oddPrimePowerDivisors h), sievedFloor i.val)) *
    (Nat.gcd b (c^(z/k)-a^(x/k)) *
        (∏ i : ↥(oddPrimePowerDivisors k), sievedFloor i.val)) *
    (Nat.gcd c (a^(x/g)+b^(y/g)) *
        (∏ i : ↥(signedOddPrimePowerDivisors g), sievedFloor i.val)) ≤ a*b*c :=
  actual_three_initial_certified_floor_product sievedFloor (fun _ _ hm => sievedFloor_le_prime hm.one_lt) ha hb hc hx hy hz hab hac hbc hg hgx hgy hhy hhz hkx hkz he

/-- Every odd prime-power order has an independently constructed prime
channel. The choice 2,3 fixes the arithmetic auxiliary source before any
candidate Beal equation is considered. -/
theorem independent_multiplier_exists {m : ℕ} (hm : IsPrimePow m) (ho : Odd m) :
    ∃ j : ℕ, 0<j ∧ (2*m*j+1).Prime := by
  obtain ⟨r,hr,_,hd,_⟩ := actual_signed_prime_power_channel
    (A:=2) (B:=3) (by decide) (by decide) (by decide) ho (dvd_refl m) ho hm
  obtain ⟨j,hj,he⟩ := odd_order_channel_multiplier hm.one_lt ho hr hd
  exact ⟨j,hj,by rwa [←he]⟩

/-- The parameter is determined by primality tests alone, not by the
candidate's output or by a conjectured threshold. The fallback is never
used on an admissible odd prime-power label. -/
noncomputable def leastMultiplier (m : ℕ) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, 0<j ∧ (2*m*j+1).Prime then Nat.find h else 1

theorem leastMultiplier_spec {m : ℕ} (hm : IsPrimePow m) (ho : Odd m) :
    0<leastMultiplier m ∧ (2*m*leastMultiplier m+1).Prime ∧
    MultiplierCertificate m (leastMultiplier m) := by
  classical
  have h := independent_multiplier_exists hm ho
  unfold leastMultiplier
  rw [dif_pos h]
  refine ⟨(Nat.find_spec h).1,(Nat.find_spec h).2,?_⟩
  intro j hj hlt hp
  exact (Nat.not_le_of_gt hlt) (Nat.find_min' h ⟨hj,hp⟩)

noncomputable def exactFloor (m : ℕ) : ℕ := 2*m*leastMultiplier m+1

theorem exactFloor_prime {m : ℕ} (hm : IsPrimePow m) (ho : Odd m) :
    (exactFloor m).Prime := (leastMultiplier_spec hm ho).2.1

theorem exactFloor_le_prime {m r : ℕ}
    (hm : IsPrimePow m) (ho : Odd m) (hr : r.Prime) (hd : m∣r-1) :
    exactFloor m≤r :=
  certified_multiplier_floor hm.one_lt ho hr hd (leastMultiplier_spec hm ho).2.2

theorem exactFloor_channel {m : ℕ} (hm : IsPrimePow m) (ho : Odd m) :
    m∣exactFloor m-1 := by
  unfold exactFloor
  refine ⟨2*leastMultiplier m,?_⟩
  rw [Nat.add_sub_cancel]
  ring

theorem sievedFloor_le_exactFloor {m : ℕ} (hm : IsPrimePow m) (ho : Odd m) :
    sievedFloor m≤exactFloor m :=
  sievedFloor_le_prime hm.one_lt ho (exactFloor_prime hm ho) (exactFloor_channel hm ho)

/-- The exact sieve thresholds in the listed cases are themselves prime.
This verifies that no additional compositeness step was omitted there. -/
theorem exact_floor_examples_prime :
    (sievedFloor 7).Prime ∧ (sievedFloor 13).Prime ∧ (sievedFloor 17).Prime ∧
    (sievedFloor 19).Prime ∧ (sievedFloor 25).Prime ∧ (sievedFloor 27).Prime ∧
    (sievedFloor 31).Prime := by decide

/-- A single actual common prime-power order forces an output base above
its rigorously sieved threshold, for arbitrary original exponents. -/
theorem actual_common_odd_prime_power_output_floor {a b c x y z m : ℕ}
    (ha : 2≤a) (hb : 2≤b) (hc : 0<c) (hx : 0<x) (hy : 0<y)
    (hm : IsPrimePow m) (ho : Odd m) (hmx : m∣x) (hmy : m∣y)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    sievedFloor m≤c := by
  have hu : 0<x/m := by
    apply Nat.pos_of_ne_zero
    intro h
    have hh := Nat.div_mul_cancel hmx
    rw [h,zero_mul] at hh
    omega
  have hv : 0<y/m := by
    apply Nat.pos_of_ne_zero
    intro h
    have hh := Nat.div_mul_cancel hmy
    rw [h,zero_mul] at hh
    omega
  have hA : 2≤a^(x/m) := ha.trans (by simpa using Nat.pow_le_pow_right (show 0<a by omega) (show 1≤x/m by omega))
  have hB : 2≤b^(y/m) := hb.trans (by simpa using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤y/m by omega))
  have hEq : (a^(x/m))^m+(b^(y/m))^m=c^z := by
    rw [←pow_mul,←pow_mul,Nat.div_mul_cancel hmx,Nat.div_mul_cancel hmy]
    exact he
  obtain ⟨r,hr,hrD,hd,_⟩ := actual_signed_prime_power_channel hA hB
    ((hab.pow_left _).pow_right _) ho (dvd_refl m) ho hm
  rw [hEq] at hrD
  exact (sievedFloor_le_prime hm.one_lt ho hr hd).trans
    (Nat.le_of_dvd hc (hr.dvd_of_dvd_pow hrD))

/-- An unbounded family of primitive candidates is excluded by a
certified multiplier. This is one restriction, not a Beal proof. -/
theorem common_order_seven_small_output_exclusion {a b c x y z : ℕ}
    (ha : 2≤a) (hb : 2≤b) (hc : 0<c) (hx : 0<x) (hy : 0<y)
    (h7x : 7∣x) (h7y : 7∣y) (hab : a.Coprime b)
    (hsmall : c<29) : a^x+b^y≠c^z := by
  intro he
  have h := actual_common_odd_prime_power_output_floor ha hb hc hx hy
    (by decide : Nat.Prime 7).isPrimePow (by decide : Odd (7:ℕ)) h7x h7y hab he
  rw [show sievedFloor 7=29 by decide] at h
  omega

#print axioms exact_floor_examples_prime
#print axioms actual_common_odd_prime_power_output_floor
#print axioms common_order_seven_small_output_exclusion
#print axioms independent_multiplier_exists
#print axioms leastMultiplier_spec
#print axioms exactFloor_prime
#print axioms exactFloor_le_prime
#print axioms exactFloor_channel
#print axioms sievedFloor_le_exactFloor
#print axioms actual_signed_initial_certified_floor_bound
#print axioms actual_difference_initial_certified_floor_bound
#print axioms actual_difference_certified_floor_divisor_bound
#print axioms actual_three_initial_certified_floor_product
#print axioms odd_order_channel_multiplier
#print axioms certified_multiplier_floor
#print axioms mod_three_multiplier_certificate
#print axioms multiplierFloor_certified
#print axioms sievedFloor_le_prime
#print axioms old_floor_le_sieved
#print axioms exact_floor_examples
#print axioms actual_signed_initial_sieved_gcd_bound
#print axioms actual_difference_initial_sieved_gcd_bound
#print axioms actual_difference_sieved_gcd_divisor_bound
#print axioms actual_three_initial_sieved_product
end ATK.BealPrimeMultiplierSieve
