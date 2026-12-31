import ATK.BealPrimePowerRamified20261231
import ATK.BealPrimePowerOriginalConstitution20261231

namespace ATK.BealRamifiedPrimePowerConstitution
open ATK.BealFermatDescent ATK.BealGeneralDyadicRamification ATK.BealDyadicAllOrientations
open ATK.BealPrimePowerOriginalConstitution ATK.BealPrimePowerRamified ATK.BealPrimePowerAllOrientations

/-- Exact original exponent transportation, preserving the cofactor y/p
as an ordinary natural index in the surviving residue. -/
theorem ramified_input_original {a b c x y z p l k : ℕ}
    (ha : 0<a) (hb : 0<b) (hx : 0<x) (hp : p.Prime) (hpo : Odd p)
    (hl : l.Prime) (hlp : l≠p) (hk : 0<k) (hbase : l-1∣p-1)
    (hla : l∣a) (hpa : p∣a) (hqx : l^k∣x) (hpy : p∣y) (hpz : p∣z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    (b^(y/p))^(p-1) ≡ 1 [MOD l^(k+1)] := by
  obtain ⟨r,hr⟩ := hqx
  obtain ⟨u,hu⟩ := hpy
  obtain ⟨v,hv⟩ := hpz
  have hr0 : r≠0 := by intro h; rw [h,mul_zero] at hr; omega
  have hnew : (a^r)^(l^k)+(b^u)^p=(c^v)^p := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm r (l^k),mul_comm u p,mul_comm v p,←hr,←hu,←hv]
    exact he
  have hh := ramified_difference_prime_power (pow_pos ha _) (pow_pos hb _) hp hpo
    hl hlp hk hbase (dvd_pow hla hr0) (dvd_pow hpa hr0) (Nat.Coprime.pow _ _ hab) hnew
  rw [hu,Nat.mul_comm p u,Nat.mul_div_cancel _ hp.pos]
  exact hh

theorem ramified_output_original {a b c x y z p l k : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hz : 0<z)
    (hp : p.Prime) (hpo : Odd p) (hl : l.Prime) (hlp : l≠p) (hk : 0<k)
    (hbase : l-1∣p-1) (hlc : l∣c) (hpc : p∣c)
    (hpx : p∣x) (hpy : p∣y) (hqz : l^k∣z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) :
    (a^(x/p))^(p-1) ≡ 1 [MOD l^(k+1)] ∧
    (b^(y/p))^(p-1) ≡ 1 [MOD l^(k+1)] := by
  obtain ⟨r,hr⟩ := hpx
  obtain ⟨u,hu⟩ := hpy
  obtain ⟨v,hv⟩ := hqz
  have hv0 : v≠0 := by intro h; rw [h,mul_zero] at hv; omega
  have hnew : (a^r)^p+(b^u)^p=(c^v)^(l^k) := by
    rw [←pow_mul,←pow_mul,←pow_mul,mul_comm r p,mul_comm u p,mul_comm v (l^k),←hr,←hu,←hv]
    exact he
  have hh := ramified_sum_prime_power (pow_pos ha _) (pow_pos hb _) (pow_pos hc _) hp hpo
    hl hlp hk hbase (dvd_pow hlc hv0) (dvd_pow hpc hv0) (Nat.Coprime.pow _ _ hab) hnew
  have hh' := ramified_sum_prime_power (pow_pos hb _) (pow_pos ha _) (pow_pos hc _) hp hpo
    hl hlp hk hbase (dvd_pow hlc hv0) (dvd_pow hpc hv0) (Nat.Coprime.pow _ _ hab.symm)
    (by rw [add_comm]; exact hnew)
  rw [hr,hu,Nat.mul_comm p r,Nat.mul_comm p u,
    Nat.mul_div_cancel _ hp.pos,Nat.mul_div_cancel _ hp.pos]
  exact ⟨hh,hh'⟩

def RamifiedPrimePowerRestriction (a b c x y z : ℕ) : Prop :=
  ∀ p l k : ℕ, p.Prime → Odd p → l.Prime → l≠p → 0<k → l-1∣p-1 →
    ((l^k∣x ∧ p∣y ∧ p∣z ∧ l∣a ∧ p∣a) →
        (b^(y/p))^(p-1) ≡ 1 [MOD l^(k+1)]) ∧
    ((l^k∣y ∧ p∣x ∧ p∣z ∧ l∣b ∧ p∣b) →
        (a^(x/p))^(p-1) ≡ 1 [MOD l^(k+1)]) ∧
    ((p∣x ∧ p∣y ∧ l^k∣z ∧ l∣c ∧ p∣c) →
        (a^(x/p))^(p-1) ≡ 1 [MOD l^(k+1)] ∧
        (b^(y/p))^(p-1) ≡ 1 [MOD l^(k+1)])

theorem ramified_restriction_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hab : a.Coprime b) (he : a^x+b^y=c^z) : RamifiedPrimePowerRestriction a b c x y z := by
  intro p l k hp hpo hl hlp hk hbase
  refine ⟨?_,?_,?_⟩
  · rintro ⟨hqx,hpy,hpz,hla,hpa⟩
    exact ramified_input_original ha hb hx hp hpo hl hlp hk hbase hla hpa hqx hpy hpz hab he
  · rintro ⟨hqy,hpx,hpz,hlb,hpb⟩
    exact ramified_input_original hb ha hy hp hpo hl hlp hk hbase hlb hpb hqy hpx hpz hab.symm
      (by rw [add_comm]; exact he)
  · rintro ⟨hpx,hpy,hqz,hlc,hpc⟩
    exact ramified_output_original ha hb hc hz hp hpo hl hlp hk hbase hlc hpc hpx hpy hqz hab he

/-- A concrete infinite Q6 sector (5,13,13): ramified singleton base
must satisfy the exact unit congruence modulo 25. -/
theorem five_thirteen_ramified_input {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha5 : 5∣a) (ha13 : 13∣a)
    (hab : a.Coprime b) (he : a^5+b^13=c^13) :
    b^12 ≡ 1 [MOD 25] := by
  exact ramified_difference_prime_power (l:=5) (k:=1) ha hb (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ha5 ha13 hab he


/-- The ramified (5,13,13) sector retains exactly four possible residue
classes of the repeated-exponent input, not a guessed scalar value. -/
theorem five_thirteen_ramified_input_residues {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha5 : 5∣a) (ha13 : 13∣a)
    (hab : a.Coprime b) (he : a^5+b^13=c^13) :
    b%25=1 ∨ b%25=7 ∨ b%25=18 ∨ b%25=24 := by
  have hh := five_thirteen_ramified_input ha hb ha5 ha13 hab he
  change b^12%25=1 at hh
  rw [Nat.pow_mod] at hh
  have h : ∀ r : Fin 25, r.val^12%25=1 →
      r.val=1 ∨ r.val=7 ∨ r.val=18 ∨ r.val=24 := by decide
  exact h ⟨b%25,Nat.mod_lt _ (by decide)⟩ hh


/-- Exact logical strictness of the new necessary gate versus 540's gate.
This positive coprime tuple satisfies the older gate and mod8/mod9
equation tests, but fails the ramified gate. It is NOT a solution of
the original equation or a counterexample to Beal. -/
theorem ramified_gate_strict_vs_unramified :
    (65:ℕ).Coprime 2 ∧ (65:ℕ).Coprime 97 ∧ (2:ℕ).Coprime 97 ∧
    ((65:ℕ)^5+2^13)%8=97^13%8 ∧
    ((65:ℕ)^5+2^13)%9=97^13%9 ∧
    PrimePowerRamificationRestriction 65 2 97 5 13 13 ∧
    ¬RamifiedPrimePowerRestriction 65 2 97 5 13 13 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,?_⟩
  · intro p l k hp hpo hl hk hbase hfail
    refine ⟨?_,?_,?_⟩
    · rintro ⟨hqx,hpy,hpz,hla⟩
      have hp13 : p=13 := ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp hpy).resolve_left hp.ne_one
      have hl5 : l=5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp
        ((dvd_pow_self l hk.ne').trans hqx)).resolve_left hl.ne_one
      subst p
      subst l
      norm_num at hbase
    · rintro ⟨hqy,hpx,hpz,hlb⟩
      have hp5 : p=5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hpx).resolve_left hp.ne_one
      subst p
      norm_num at hpz
    · rintro ⟨hpx,hpy,hqz,hlc⟩
      have hp5 : p=5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hpx).resolve_left hp.ne_one
      subst p
      norm_num at hpy
  · intro H
    have hh := (H 13 5 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).1 ⟨by decide,by decide,by decide,by decide,by decide⟩
    norm_num [Nat.ModEq] at hh


/-- Direct composition of 540 and 541: when failure of the higher
divisibility layer forces p to ramify, its exact residual quotient also
forces the other base to have the specified prime-power residue. -/
theorem forced_ramified_difference_residue {a b c p l k : ℕ}
    (ha : 0<a) (hb : 0<b) (hp : p.Prime) (hpo : Odd p)
    (hl : l.Prime) (hlp : l≠p) (hk : 0<k)
    (hbase : l*(l-1)∣p-1) (hfail : ¬l^(k+1)*(l-1)∣p-1)
    (hla : l∣a) (hab : a.Coprime b) (he : a^(l^k)+b^p=c^p) :
    p∣a ∧ b^(p-1) ≡ 1 [MOD l^(k+1)] := by
  have hpa := prime_power_difference_forces_ramification ha hb hp hl hk hbase hfail hla hab he
  exact ⟨hpa,ramified_difference_prime_power ha hb hp hpo hl hlp hk
    (dvd_trans (dvd_mul_left (l-1) l) hbase) hla hpa hab he⟩

theorem forced_ramified_sum_residue {a b c p l k : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hp : p.Prime) (hpo : Odd p)
    (hl : l.Prime) (hlp : l≠p) (hk : 0<k)
    (hbase : l*(l-1)∣p-1) (hfail : ¬l^(k+1)*(l-1)∣p-1)
    (hlc : l∣c) (hab : a.Coprime b) (he : a^p+b^p=c^(l^k)) :
    p∣c ∧ a^(p-1) ≡ 1 [MOD l^(k+1)] ∧ b^(p-1) ≡ 1 [MOD l^(k+1)] := by
  have hpc := prime_power_sum_forces_ramification ha hb hp hpo hl hk hbase hfail hlc hab he
  have hd : l-1∣p-1 := dvd_trans (dvd_mul_left (l-1) l) hbase
  exact ⟨hpc,ramified_sum_prime_power ha hb hc hp hpo hl hlp hk hd hlc hpc hab he,
    ramified_sum_prime_power hb ha hc hp hpo hl hlp hk hd hlc hpc hab.symm
      (by rw [add_comm]; exact he)⟩

/-- Concrete combined example with singleton exponent 25, repeated
prime 41. Earlier proof forced 41|a; new composition also forces
b^40=1 mod125. -/
theorem twentyfive_fortyone_combined_input {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha5 : 5∣a) (hab : a.Coprime b)
    (he : a^25+b^41=c^41) : 41∣a ∧ b^40 ≡ 1 [MOD 125] := by
  exact forced_ramified_difference_residue (l:=5) (k:=2) ha hb (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ha5 hab he


/-- Compress the actual combined (25,41,41) residue via the exact
odd-prime valuation law. The cofactor 10 has v5=1, leaving exactly
the order-4 power test at modulus 25. -/
theorem twentyfive_fortyone_compressed_input {a b c : ℕ}
    (ha : 0<a) (hb : 0<b) (ha5 : 5∣a) (hab : a.Coprime b)
    (he : a^25+b^41=c^41) : 41∣a ∧ b^4 ≡ 1 [MOD 25] := by
  have hh := twentyfive_fortyone_combined_input ha hb ha5 hab he
  refine ⟨hh.1,?_⟩
  by_cases hb1 : b=1
  · simp [hb1, Nat.ModEq]
  have hb' : 1<b := by omega
  have hcop : b.Coprime 5 := by
    apply Nat.Coprime.symm
    rw [(by decide : Nat.Prime 5).coprime_iff_not_dvd]
    intro h
    have hG := Nat.dvd_gcd ha5 h
    rw [hab.gcd_eq_one] at hG
    exact (by decide : Nat.Prime 5).not_dvd_one hG
  have hval := ramified_residue_valuation (l:=5) (p:=41) (k:=2)
    (by decide) (by decide) (by decide) hb' hcop (by decide) hh.2
  change 3≤padicValNat 5 (b^4-1)+padicValNat 5 10 at hval
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hv : padicValNat 5 10=1 := by
    rw [show (10:ℕ)=5*2 by decide,padicValNat.mul (by decide : (5:ℕ)≠0)
      (by decide : (2:ℕ)≠0),padicValNat_self,padicValNat.eq_zero_of_not_dvd (by decide : ¬(5:ℕ)∣2)]
  rw [hv] at hval
  have hB : 1<b^4 := one_lt_pow₀ hb' (by decide : (4:ℕ)≠0)
  have hd : 5^2∣b^4-1 := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hB)).mpr (by omega)
  exact ((Nat.modEq_iff_dvd' hB.le).mpr hd).symm

def ExclusaoResidualPrimePowerBothBranches : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) →
    ¬ (2∣x ∧ 4∣y ∧ 4∣z) → Nat.Coprime a b →
    Q4PrimeRestriction a b x y z →
    DyadicPrimeRamificationRestriction a b x y z →
    DyadicOutputRamificationRestriction a b c x y z →
    PrimePowerRamificationRestriction a b c x y z →
    RamifiedPrimePowerRestriction a b c x y z → a^x+b^y ≠ c^z

theorem residual_unified_iff_both_branches :
    ExclusaoResidualPrimePowerUnified ↔ ExclusaoResidualPrimePowerBothBranches := by
  constructor
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 hdy hout hprime _
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 hdy hout hprime
  · intro h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 hdy hout hprime he
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hq4 hdy hout hprime
      (ramified_restriction_of_solution ha hb hc (by omega) (by omega) (by omega) hab he) he

theorem beal_iff_prime_power_both_branches :
    ATK.Conditional.Beal.BealConjecture ↔ ExclusaoResidualPrimePowerBothBranches :=
  beal_iff_prime_power_unified.trans residual_unified_iff_both_branches

#print axioms ramified_input_original
#print axioms ramified_output_original
#print axioms ramified_restriction_of_solution
#print axioms five_thirteen_ramified_input
#print axioms five_thirteen_ramified_input_residues
#print axioms ramified_gate_strict_vs_unramified
#print axioms forced_ramified_difference_residue
#print axioms forced_ramified_sum_residue
#print axioms twentyfive_fortyone_combined_input
#print axioms twentyfive_fortyone_compressed_input
#print axioms residual_unified_iff_both_branches
#print axioms beal_iff_prime_power_both_branches
end ATK.BealRamifiedPrimePowerConstitution
