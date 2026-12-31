import ATK.BealOddRamifiedFactor20261231
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-! Exact prime-power order spectrum of the actual isolated contribution.
Unlike a cardinality bound, each stage labels its fresh prime by the exact
multiplicative order of the original ratio. Ramified stages are covered by
the already certified fresh-prime producer. -/
namespace ATK.BealFreshPrimeOrderSpectrum
open ATK.BealFermatDescent ATK.BealOddRamifiedFactor
open scoped BigOperators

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

#print axioms difference_fresh_order
#print axioms actual_stage_prime_order
#print axioms actual_stage_prime_congruence
end ATK.BealFreshPrimeOrderSpectrum
