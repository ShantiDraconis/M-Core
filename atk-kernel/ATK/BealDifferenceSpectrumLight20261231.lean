import ATK.BealSignedSumProductLight20261231
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq

/-! Narrow-dependency replay of already certified historical difference
proofs. Exact bodies from ATK.BealFermatDescent (geometric quotient),
ATK.BealPowerGapBounds20261231 (endpoint bounds), ATK.BealOddRamifiedFactor20261231
(ramified freshness), ATK.BealFreshPrimeOrderSpectrum20261231 and
ATK.BealAllOrderSpectrum20261231 (actual spectrum). The sole change is
namespace/dependency packaging to avoid unrelated FltRegular and terminal
imports on the cold cache. This is historical replay, not mathematical
novelty. -/
namespace ATK.BealDifferenceLight
open scoped BigOperators
/-- The genuine quotient of c^n-b^n by c-b, defined with no division. -/
def geometricDifference (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => c^n + b*geometricDifference b c n

theorem geometricDifference_factor {b c d : ℕ} (hc : c = b+d) (n : ℕ) :
    c^n = b^n + d*geometricDifference b c n := by
  induction n with
  | zero => simp [geometricDifference]
  | succ n ih =>
    rw [pow_succ,pow_succ,geometricDifference]
    calc c^n*c = c^n*b + d*c^n := by rw [hc]; ring
      _ = _ := by nth_rw 1 [ih]; ring

/-- On every modulus for which c and b coincide, the exact quotient
    reduces to n b^(n−1). This retains the exponent n, not a guessed residue. -/
theorem geometricDifference_mod {b c m : ℕ} (h : c ≡ b [MOD m]) (n : ℕ) :
    geometricDifference b c (n+1) ≡ (n+1)*b^n [MOD m] := by
  induction n with
  | zero => simp [geometricDifference,Nat.ModEq]
  | succ n ih =>
    rw [geometricDifference]
    have hh := (h.pow (n+1)).add ((Nat.ModEq.refl b).mul ih)
    convert hh using 1
    rw [pow_succ]
    ring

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

theorem difference_fresh_order {B C d p r : ℕ} (hcd : C=B+d)
    (hp : p.Prime) (hr : r.Prime)
    (hrd : ¬r∣d) (hrQ : r∣geometricDifference B C p) :
    letI : Fact r.Prime := ⟨hr⟩
    orderOf ((C:ZMod r)/(B:ZMod r))=p := by
  letI : Fact r.Prime := ⟨hr⟩
  have he := geometricDifference_factor hcd p
  have heZ := congrArg (fun n : ℕ => (n : ZMod r)) he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at heZ
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hrQ,mul_zero,add_zero] at heZ
  have hbz : (B : ZMod r) ≠ 0 := by
    intro hbz
    rw [hbz,zero_pow hp.ne_zero] at heZ
    have hcz : (C : ZMod r)=0 := eq_zero_of_pow_eq_zero heZ
    have hcdZ := congrArg (fun n : ℕ => (n : ZMod r)) hcd
    simp only [Nat.cast_add,hbz,hcz,zero_add] at hcdZ
    exact hrd ((ZMod.natCast_eq_zero_iff _ _).mp hcdZ.symm)
  let u : ZMod r := (C : ZMod r)/(B : ZMod r)
  have hu : u^p=1 := by
    unfold u
    rw [div_pow,heZ,div_self (pow_ne_zero _ hbz)]
  have hu1 : u≠1 := by
    intro hh
    have hcb := (div_eq_iff hbz).mp hh
    rw [one_mul] at hcb
    have hcdZ := congrArg (fun n : ℕ => (n : ZMod r)) hcd
    simp only [Nat.cast_add] at hcdZ
    have hdz : (d : ZMod r)=0 := by linear_combination hcb-hcdZ
    exact hrd ((ZMod.natCast_eq_zero_iff _ _).mp hdz)
  exact ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hu)).resolve_left
    (fun h => hu1 (orderOf_eq_one_iff.mp h))

/-- For every stage j of the odd prime power in the common order,
there is a genuine prime of D whose original ratio has order p^(j+1). -/
theorem actual_stage_prime_order {B C D p k j : ℕ}
    (hB : 2≤B) (hBC : B<C) (hD : 0<D)
    (hcop : D.Coprime B) (hp : p.Prime) (ho : Odd p) (hj : j<k)
    (he : D+B^(p^k)=C^(p^k)) :
    ∃ r : ℕ, ∃ hr : r.Prime, r∣D ∧
      (letI : Fact r.Prime := ⟨hr⟩; orderOf ((C:ZMod r)/(B:ZMod r))=p^(j+1)) := by
  let B' := B^(p^j)
  let C' := C^(p^j)
  let d := C'-B'
  have hn : 0<p^j := pow_pos hp.pos _
  have hB' : 2≤B' := by
    have h := Nat.pow_le_pow_right (show 0<B by omega) (show 1≤p^j by omega)
    simpa [B'] using hB.trans (by simpa using h)
  have hBC' : B'<C' := Nat.pow_lt_pow_left hBC hn.ne'
  have hd : 0<d := by dsimp[d];omega
  have hcd : C'=B'+d := by dsimp[d];omega
  have hDsub : C^(p^k)-B^(p^k)=D := by omega
  have hdD : d∣D := by
    have hh := Nat.pow_sub_pow_dvd_pow_sub_pow C B (pow_dvd_pow p (show j≤k by omega))
    rw [hDsub] at hh
    exact hh
  have hcopd : d.Coprime B' := (hcop.of_dvd_left hdD).pow_right _
  obtain ⟨r,hr,hrQ,hrd⟩ := odd_prime_fresh_divisor hB' hd hcd hcopd hp ho
  have hQsub : C^(p^(j+1))-B^(p^(j+1))=d*geometricDifference B' C' p := by
    rw [pow_succ p j,pow_mul,pow_mul]
    have hfac := geometricDifference_factor hcd p
    change C'^p-B'^p=d*geometricDifference B' C' p
    omega
  have hdiv : C^(p^(j+1))-B^(p^(j+1)) ∣ D := by
    have hh := Nat.pow_sub_pow_dvd_pow_sub_pow C B (pow_dvd_pow p (show j+1≤k by omega))
    rwa [hDsub] at hh
  have hrD : r∣D := dvd_trans (by rw [hQsub];exact dvd_mul_of_dvd_right hrQ _) hdiv
  refine ⟨r,hr,hrD,?_⟩
  letI : Fact r.Prime := ⟨hr⟩
  have horder := difference_fresh_order hcd hp hr hrd hrQ
  change orderOf (((C^ (p^j):ℕ):ZMod r)/((B^(p^j):ℕ):ZMod r))=p at horder
  push_cast at horder
  rw [←div_pow] at horder
  letI : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime_pow
  · intro h
    rw [h,orderOf_one] at horder
    exact hp.ne_one horder.symm
  · rw [pow_succ,pow_mul]
    calc
      (((C:ZMod r)/(B:ZMod r))^(p^j))^p = (((C:ZMod r)/(B:ZMod r))^(p^j))^(orderOf (((C:ZMod r)/(B:ZMod r))^(p^j))) := congrArg (fun n : ℕ => (((C:ZMod r)/(B:ZMod r))^(p^j))^n) horder.symm
      _ = 1 := pow_orderOf_eq_one _

/-- The original ratio order yields a prime congruence channel with
the entire p-power modulus, not only its prime radical. -/
theorem actual_stage_prime_congruence {B C D p k j : ℕ}
    (hB : 2≤B) (hBC : B<C) (hD : 0<D)
    (hcop : D.Coprime B) (hp : p.Prime) (ho : Odd p) (hj : j<k)
    (he : D+B^(p^k)=C^(p^k)) :
    ∃ r : ℕ, ∃ hr : r.Prime, r∣D ∧ p^(j+1)∣r-1 ∧
      (letI : Fact r.Prime := ⟨hr⟩; orderOf ((C:ZMod r)/(B:ZMod r))=p^(j+1)) := by
  obtain ⟨r,hr,hrD,horder⟩ := actual_stage_prime_order hB hBC hD hcop hp ho hj he
  letI : Fact r.Prime := ⟨hr⟩
  have hn : ((C:ZMod r)/(B:ZMod r))≠0 := by
    intro h
    rw [h,orderOf_zero] at horder
    have hh : 0<p^(j+1) := pow_pos hp.pos _
    omega
  have hdiv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  rw [horder] at hdiv
  exact ⟨r,hr,hrD,hdiv,horder⟩

noncomputable def oddPrimePowerDivisors (g : ℕ) : Finset ℕ := by
  classical
  exact g.divisors.filter (fun m => Odd m ∧ IsPrimePow m)

/-- Every odd prime-power divisor of the entire shared order yields a
prime of the isolated contribution with that exact original ratio order. -/
theorem actual_prime_power_divisor_channel {B C D g m : ℕ}
    (hB : 2≤B) (hBC : B<C) (hD : 0<D) (hcop : D.Coprime B)
    (he : D+B^g=C^g) (hodd : Odd m) (hpow : IsPrimePow m) (hm : m∣g) :
    ∃ r : ℕ, ∃ hr : r.Prime, r∣D ∧ m∣r-1 ∧
      (letI : Fact r.Prime := ⟨hr⟩; orderOf ((C:ZMod r)/(B:ZMod r))=m) := by
  obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff m).mp hpow
  have hpodd : Odd p := hp.odd_of_ne_two (by
    intro h
    have h2m : 2∣m := by rw [←hpk,h];exact dvd_pow_self 2 hk.ne'
    exact hodd.not_two_dvd_nat h2m)
  let D' := C^(p^k)-B^(p^k)
  have hD' : 0<D' := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hBC (pow_ne_zero k hp.ne_zero))
  have hDsub : C^g-B^g=D := by omega
  have hdiv : D'∣D := by
    have hh := Nat.pow_sub_pow_dvd_pow_sub_pow C B (show p^k∣g by rwa [hpk])
    rwa [hDsub] at hh
  have hE : D'+B^(p^k)=C^(p^k) := by
    dsimp[D']
    have h := Nat.pow_lt_pow_left hBC (pow_ne_zero k hp.ne_zero)
    omega
  obtain ⟨r,hr,hrD,hrcong,hord⟩ := actual_stage_prime_congruence hB hBC hD'
    (hcop.of_dvd_left hdiv) hp hpodd (j:=k-1) (by omega) hE
  have hkk : k-1+1=k := by omega
  rw [hkk,hpk] at hrcong hord
  exact ⟨r,hr,dvd_trans hrD hdiv,hrcong,hord⟩

/-- Distinct order labels, even from different prime-power ladders,
must correspond to distinct prime divisors of the same base. -/
theorem actual_all_odd_prime_power_spectrum {B C a x g : ℕ}
    (hB : 2≤B) (hBC : B<C) (ha : 0<a) (hx : 0<x)
    (hcop : a.Coprime B) (he : a^x+B^g=C^g) :
    ∃ r : (↥(oddPrimePowerDivisors g)) → ℕ, Function.Injective r ∧
      ∀ i, ∃ hr : (r i).Prime, r i∣a ∧ i.val∣r i-1 ∧
        (letI : Fact (r i).Prime := ⟨hr⟩;
         orderOf ((C:ZMod (r i))/(B:ZMod (r i)))=i.val) := by
  classical
  have h : ∀ i : ↥(oddPrimePowerDivisors g), ∃ r : ℕ, ∃ hr : r.Prime,
      r∣a^x ∧ i.val∣r-1 ∧
      (letI : Fact r.Prime := ⟨hr⟩; orderOf ((C:ZMod r)/(B:ZMod r))=i.val) := by
    intro i
    obtain ⟨hd,ho,hp⟩ := Finset.mem_filter.mp i.property
    exact actual_prime_power_divisor_channel hB hBC (pow_pos ha _) (hcop.pow_left _) he ho hp (Nat.dvd_of_mem_divisors hd)
  choose r hr hd hc ho using h
  refine ⟨r,?_,fun i => ⟨hr i,(hr i).dvd_of_dvd_pow (hd i),hc i,ho i⟩⟩
  intro i j hij
  have hi' : orderOf ((C:ZMod (r i))*(B:ZMod (r i))⁻¹)=i.val := by
    letI : Fact (r i).Prime := ⟨hr i⟩
    simpa [div_eq_mul_inv] using ho i
  have hj' : orderOf ((C:ZMod (r j))*(B:ZMod (r j))⁻¹)=j.val := by
    letI : Fact (r j).Prime := ⟨hr j⟩
    simpa [div_eq_mul_inv] using ho j
  exact Subtype.ext (hi'.symm.trans ((congrArg (fun n : ℕ => orderOf ((C:ZMod n)*(B:ZMod n)⁻¹)) hij).trans hj'))

#print axioms actual_all_odd_prime_power_spectrum
#print axioms actual_prime_power_divisor_channel
end ATK.BealDifferenceLight
