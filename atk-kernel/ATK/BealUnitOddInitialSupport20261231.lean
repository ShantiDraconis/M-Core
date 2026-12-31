import ATK.BealOddSumRamifiedSupport20261231
import ATK.BealConsecutivePowerDescent20261231

namespace ATK.BealUnitOddInitialSupport
open ATK.BealOddRamifiedFactor ATK.BealOddPrimeSumChannel

private theorem two_pow_gt_add_two (n : ℕ) (hn : 3≤n) : n+2 < 2^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3+(k+1)=3+k+1 by omega,pow_succ]
    omega

/-- The sole small odd-prime quotient exception is (B,q)=(2,3).
This exact bound uses the full factor (1+B), not just congruences. -/
theorem unit_odd_quotient_gt_prime {B q Q : ℕ}
    (hB : 2≤B) (hq : q.Prime) (ho : Odd q)
    (hex : ¬ (B=2 ∧ q=3))
    (he : (1+B)*Q=1+B^q) : q<Q := by
  have hq2 := hq.two_le
  obtain ⟨j,hj⟩ := ho
  have hq3 : 3≤q := by omega
  by_cases hq' : q=3
  · have hB3 : 3≤B := by omega
    have hBB : 9≤B*B := Nat.mul_le_mul hB3 hB3
    have hp : 3*(1+B)<B^3 := by
      calc
        3*(1+B) ≤ 4*B := by omega
        _ < 9*B := by omega
        _ ≤ B^3 := by
          rw [show B^3=(B*B)*B by ring]
          exact Nat.mul_le_mul_right B hBB
    rw [hq'] at he ⊢
    by_contra! h
    have hle := Nat.mul_le_mul_left (1+B) h
    rw [he,mul_comm (1+B) 3] at hle
    omega
  · have hq5 : 5≤q := by omega
    have hpow : q<2^(q-2) := by
      have h := two_pow_gt_add_two (q-2) (by omega)
      omega
    have hqpow : 2*q < 2^(q-1) := by
      have hQ := Nat.mul_lt_mul_of_pos_right hpow (by decide : 0<(2:ℕ))
      rwa [←pow_succ,show q-2+1=q-1 by omega,mul_comm q 2] at hQ
    have hp : (1+B)*q<B^q := by
      calc
        (1+B)*q ≤ (2*B)*q := Nat.mul_le_mul_right q (by omega)
        _ = B*(2*q) := by ring
        _ < B*2^(q-1) := Nat.mul_lt_mul_of_pos_left hqpow (by omega)
        _ ≤ B*B^(q-1) := Nat.mul_le_mul_left B (Nat.pow_le_pow_left hB _)
        _ = B^q := by rw [←pow_succ',show q-1+1=q by omega]
    by_contra! h
    have hh := Nat.mul_le_mul_left (1+B) h
    rw [he] at hh
    omega

/-- One genuinely new prime outside the initial support of 1+B.
Ramification is preserved exactly via the valuation-one quotient. -/
theorem unit_odd_sum_fresh_prime {B q Q : ℕ}
    (hB : 2≤B) (hq : q.Prime) (ho : Odd q)
    (hex : ¬ (B=2 ∧ q=3))
    (he : (1+B)*Q=1+B^q) :
    ∃ r : ℕ, r.Prime ∧ r∣Q ∧ ¬r∣1+B := by
  have hQ := unit_odd_quotient_gt_prime hB hq ho hex he
  have hcop : (1:ℕ).Coprime B := Nat.coprime_one_left _
  have hfac : (1+B)*Q=(1:ℕ)^q+B^q := by simpa using he
  by_contra! hn
  have huniq : ∀ {r}, r.Prime → r∣Q → r=q := fun hr hrQ =>
    sum_quotient_common_prime (by decide) hq ho hcop hfac hr (hn _ hr hrQ) hrQ
  have hqpow := Nat.eq_prime_pow_of_unique_prime_dvd (show Q≠0 by omega) huniq
  obtain ⟨r,hr,hrQ⟩ := Nat.exists_prime_and_dvd (show Q≠1 by have := hq.two_le; omega)
  have hrq := huniq hr hrQ
  have hqd : q∣1+B := hrq ▸ hn r hr hrQ
  letI : Fact q.Prime := ⟨hq⟩
  have hv := padicValNat.pow_add_pow ho hqd hq.not_dvd_one ho
  rw [←hfac,padicValNat.mul (by omega) (by omega),padicValNat_self] at hv
  have hv1 : padicValNat q Q=1 := by omega
  rw [hqpow,padicValNat.prime_pow] at hv1
  have heq : Q=q := by rw [hqpow,hv1,pow_one]
  omega

/-- Actual unit summand with a prime dividing the other exponent.
The exceptional pair would give c^z=9, impossible for z>2.
The entire initial support is retained and a fresh prime is forced. -/
theorem unit_odd_order_initial_support {b c u q z : ℕ}
    (hb : 2≤b) (hu : 0<u) (hc : 0<c) (hz : 2<z)
    (hq : q.Prime) (ho : Odd q)
    (he : 1+b^(q*u)=c^z) :
    (1+b^u).primeFactors.card+1 ≤ c.primeFactors.card := by
  let B := b^u
  have hB : 2≤B := hb.trans (by simpa [B] using Nat.pow_le_pow_right (show 0<b by omega) (show 1≤u by omega))
  have he' : 1+B^q=c^z := by dsimp [B]; rw [←pow_mul,mul_comm u q]; exact he
  have hex : ¬ (B=2 ∧ q=3) := by
    rintro ⟨hB2,hq3⟩
    rw [hB2,hq3] at he'
    norm_num at he'
    have hc2 : 2≤c := by
      by_contra! h
      have hh := Nat.pow_le_pow_left (show c≤1 by omega) z
      simp only [one_pow] at hh
      omega
    have hh : 8≤c^z := calc
      8=(2:ℕ)^3 := by decide
      _≤c^3 := Nat.pow_le_pow_left hc2 _
      _≤c^z := Nat.pow_le_pow_right hc (by omega)
    by_cases hC : c=2
    · rw [hC] at he'
      have hz3 : z=3 ∨ 4≤z := by omega
      rcases hz3 with hz3|hz4
      · rw [hz3] at he'; norm_num at he'
      · have hl := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hz4
        omega
    · have hh27 : 27≤c^z := calc
        27=(3:ℕ)^3 := by decide
        _≤c^3 := Nat.pow_le_pow_left (by omega) _
        _≤c^z := Nat.pow_le_pow_right hc (by omega)
      omega
  obtain ⟨Q,hQ⟩ := ho.nat_add_dvd_pow_add_pow (x:=1) (y:=B)
  have hf : (1+B)*Q=1+B^q := by simpa using hQ.symm
  obtain ⟨r,hr,hrQ,hrnot⟩ := unit_odd_sum_fresh_prime hB hq ho hex hf
  have hprod : c^z=(1+B)*Q := he'.symm.trans hf.symm
  have hD := pow_pos hc z
  have hd : 1+B∣c^z := ⟨Q,hprod⟩
  have hqd : Q∣c^z := by rw [hprod]; exact dvd_mul_left _ _
  have hstep := fresh_prime_card_step hD.ne' hd hqd hr hrQ hrnot
  rw [Nat.primeFactors_pow c (by omega : z≠0)] at hstep
  exact hstep

theorem unit_odd_order_output_at_least_two {b c y z q : ℕ}
    (hb : 2≤b) (hy : 0<y) (hc : 0<c) (hz : 2<z)
    (hq : q.Prime) (ho : Odd q) (hdiv : q∣y)
    (he : 1+b^y=c^z) : 2≤c.primeFactors.card := by
  obtain ⟨u,hu⟩ := hdiv
  have hu0 : 0<u := by
    by_contra! h
    have h0 : u=0 := by omega
    rw [h0,mul_zero] at hu
    omega
  have hstep := unit_odd_order_initial_support hb hu0 hc hz hq ho (by simpa only [hu] using he)
  have hB : 1<1+b^u := by have := pow_pos (show 0<b by omega) u; omega
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show 1+b^u≠1 by omega)
  have hm := hr.mem_primeFactors hrd (by omega : 1+b^u≠0)
  have hcard := Finset.card_pos.mpr ⟨r,hm⟩
  omega

/-- Positive exponents with gcd one are included: no relation between y
and z is assumed. A prime-power output cannot occur in this sector. -/
theorem unit_odd_order_prime_power_excluded {b p s y z q : ℕ}
    (hb : 2≤b) (hy : 0<y) (hp : p.Prime) (hs : 0<s)
    (hz : 2<z) (hq : q.Prime) (ho : Odd q) (hdiv : q∣y) :
    1+b^y ≠ (p^s)^z := by
  intro he
  have hh := unit_odd_order_output_at_least_two hb hy (pow_pos hp.pos s) hz hq ho hdiv he
  rw [Nat.primeFactors_pow p hs.ne', hp.primeFactors] at hh
  simp at hh

/-- Exact remaining signature for the prime-power output in the unit
branch: the opposite exponent is a dyadic power, the opposite base is
even, and the output exponent is odd. This includes the coprime-exponent
sector without using any common-order premise. -/
theorem unit_prime_power_output_forces_dyadic_signature {b p s y z : ℕ}
    (hb : 2≤b) (hy : 2<y) (hp : p.Prime) (hs : 0<s)
    (hz : 2<z) (he : 1+b^y=(p^s)^z) :
    (∃ k : ℕ, 2≤k ∧ y=2^k) ∧ b%2=0 ∧ Odd z := by
  obtain ⟨k,hk⟩|⟨q,hq,hdiv,ho⟩ := y.eq_two_pow_or_exists_odd_prime_and_dvd
  · have hk2 : 2≤k := by
      by_contra! h
      have hh := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show k≤1 by omega)
      rw [←hk] at hh
      norm_num at hh
      omega
    have hy2 : 2∣y := by rw [hk]; exact pow_dvd_pow 2 (show 1≤k by omega)
    have hym : y%2=0 := Nat.dvd_iff_mod_eq_zero.mp hy2
    have hbm : b%2=0 := by
      by_contra! hn
      have hb1 : b%2=1 := by omega
      have hc0 : (p^s)%2=0 := by
        have hh := congrArg (fun n : ℕ => n%2) he
        change (1+b^y)%2=(p^s)^z%2 at hh
        rw [Nat.add_mod,ATK.BealParity.pow_mod_two_exact b y (by omega),
          ATK.BealParity.pow_mod_two_exact (p^s) z (by omega),hb1] at hh
        norm_num at hh
        omega
      have hB8 : b^y%8=1 := by
        rw [ATK.BealParity.power_mod_eight_exact _ _ (by omega)]
        simp [ATK.BealParity.dyadicResidue,hb1,hym]
      have hC8 : (p^s)^z%8=0 := by
        rw [ATK.BealParity.power_mod_eight_exact _ _ (by omega)]
        simp [ATK.BealParity.dyadicResidue,hc0]
      have hh := congrArg (fun n : ℕ => n%8) he
      change (1+b^y)%8=(p^s)^z%8 at hh
      rw [Nat.add_mod,hB8,hC8] at hh
      norm_num at hh
    have hcop := ATK.BealFermatDescent.unit_summand_exponents_coprime (show 0<b by omega) he
    have hnz : ¬2∣z := by
      intro h
      have hd := Nat.dvd_gcd hy2 h
      rw [hcop.gcd_eq_one] at hd
      exact (by decide : ¬2∣(1:ℕ)) hd
    refine ⟨⟨k,hk2,hk⟩,hbm,?_⟩
    have hm : z%2=1 := by
      by_contra! h
      apply hnz
      exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact ⟨z/2,by omega⟩
  · exact False.elim (unit_odd_order_prime_power_excluded hb (by omega) hp hs hz hq ho hdiv he)

/-- The complete unit / opposite prime-power sector is impossible.
The output is not assumed prime-power: an odd divisor of its exponent
forces output base exactly two, then the independent initial-support
descent and parity eliminate it. Even output was already certified. -/
theorem unit_opposite_prime_power_excluded {p s c y z : ℕ}
    (hp : p.Prime) (hs : 0<s) (hc : 0<c) (hy : 2<y) (hz : 2<z) :
    1+(p^s)^y ≠ c^z := by
  intro he
  by_cases hze : 2∣z
  · exact ATK.BealUnitEvenOutput.unit_prime_power_even_output_excluded hp hz hze he
  · obtain ⟨q,hq,hqz⟩ := Nat.exists_prime_and_dvd (show z≠1 by omega)
    have ho : Odd q := by
      rcases hq.eq_two_or_odd' with hq2|ho
      · exact False.elim (hze (hq2 ▸ hqz))
      · exact ho
    obtain ⟨u,hu⟩ := hqz
    have hu0 : 0<u := by
      by_contra! h
      have h0 : u=0 := by omega
      rw [h0,mul_zero] at hu
      omega
    have he' : (p^s)^y+(1:ℕ)^q=(c^u)^q := by
      calc
        (p^s)^y+(1:ℕ)^q = 1+(p^s)^y := by simp [add_comm]
        _ = c^z := he
        _ = (c^u)^q := by rw [←pow_mul,mul_comm u q,←hu]
    obtain ⟨l,hl,hla,_,hlq⟩ :=
      ATK.BealPrimePowerChannel.difference_prime_power_support hq ho (by omega : 0<y)
        (pow_pos hp.pos _) (by decide : 0<(1:ℕ)) (Nat.coprime_one_right _)
        (show (p^s)^y+(1:ℕ)^(q^(0+1))=(c^u)^(q^(0+1)) by simpa using he')
    have hlp := ATK.BealCompositeDifference.prime_eq_of_dvd_power hl hp hla
    have hpq : p≠q := hlp ▸ hlq
    have hpn : ¬p∣q := fun h => hpq (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    have hn0 : 0<n := by have := hq.two_le; omega
    rw [hn] at hpn he'
    have hgap := ATK.BealCompositeDifference.difference_prime_power_separation hp hs
      (by decide : 0<(1:ℕ)) hn0 (Nat.coprime_one_right _) hpn he'
    have hc2 : c=2 := by
      have hle : c≤c^u := Nat.le_self_pow hu0.ne' c
      have hcn : c≠1 := by intro h; rw [h,one_pow] at hgap; omega
      norm_num at hgap
      omega
    have hpbase : 2≤p^s := hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ s by omega))
    rw [hc2] at he
    obtain ⟨_,hb_even,_⟩ := unit_prime_power_output_forces_dyadic_signature hpbase hy
      (by decide : Nat.Prime 2) (by decide : 0<(1:ℕ)) hz (by simpa using he)
    have hh := congrArg (fun n : ℕ => n%2) he
    change (1+(p^s)^y)%2=(2:ℕ)^z%2 at hh
    rw [Nat.add_mod,ATK.BealParity.pow_mod_two_exact (p^s) y (by omega),
      ATK.BealParity.pow_mod_two_exact 2 z (by omega),hb_even] at hh
    norm_num at hh

#print axioms unit_opposite_prime_power_excluded
#print axioms unit_prime_power_output_forces_dyadic_signature
#print axioms unit_odd_quotient_gt_prime
#print axioms unit_odd_sum_fresh_prime
#print axioms unit_odd_order_initial_support
#print axioms unit_odd_order_output_at_least_two
#print axioms unit_odd_order_prime_power_excluded
end ATK.BealUnitOddInitialSupport

namespace ATK.BealUnitOddInitialSupport
open ATK.BealConsecutivePowerDescent ATK.BealCompositeDifference
open ATK.BealPowerGapBounds
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentPrecision ATK.BealUnitEvenOutput ATK.BealParity ATK.BealTriadic

/-- The exact initial prime support is preserved in both unit orientations,
without any common-divisor assumption on the other exponents. -/
def UnitOddInitialRestriction (a b c x y z : ℕ) : Prop :=
  (∀ q u : ℕ, q.Prime → Odd q → 0<u → a=1 → 2≤b → y=q*u →
    (1+b^u).primeFactors.card+1 ≤ c.primeFactors.card) ∧
  (∀ q u : ℕ, q.Prime → Odd q → 0<u → b=1 → 2≤a → x=q*u →
    (1+a^u).primeFactors.card+1 ≤ c.primeFactors.card)

theorem unit_odd_initial_restriction_of_solution {a b c x y z : ℕ}
    (hc : 0<c) (hz : 2<z) (he : a^x+b^y=c^z) :
    UnitOddInitialRestriction a b c x y z := by
  constructor
  · intro q u hq ho hu ha hb hy
    rw [ha,one_pow,hy] at he
    exact unit_odd_order_initial_support hb hu hc hz hq ho he
  · intro q u hq ho hu hb ha hx
    rw [hb,one_pow,hx,add_comm] at he
    exact unit_odd_order_initial_support ha hu hc hz hq ho he

def ExclusaoResidualDescidaUnitOddInitial : Prop :=
  ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<x → 2<y → 2<z →
    ¬ 3∣Nat.gcd x (Nat.gcd y z) → ¬ 4∣Nat.gcd x (Nat.gcd y z) →
    ¬ (4∣x ∧ 4∣y ∧ 2∣z) → ¬ (4∣x ∧ 2∣y ∧ 4∣z) → ¬ (2∣x ∧ 4∣y ∧ 4∣z) →
    Nat.Coprime a b → Q4PrimeRestriction a b x y z →
    Q4CubicExactRestrictionFourthNonresidue a b c x y z →
    Q4CubicEighthRestriction a b c x y z →
    Q4CubicBothThirdRestriction a b c x y z →
    Q4OddCubicRestriction a b c x y z → Q4PrimeFiveRestriction a b c x y z →
    Q4EvenLiftRestriction a b c x y z → Q4UnifiedPrimeRestriction a b c x y z →
    Q4CubicLiftSupportRestriction a b c x y z →
    UnitBaseRestriction a b c x y z → RegularExponentRestriction x y z →
    Q4OddEvenEvenExclusion a b c x y z → OutputPrimeSpectrumRestriction c x y →
    AllPrimePowerRestriction a b c x y z → DyadicDifferenceRestriction a b x y z →
    SixSixTwoExclusion x y z → PrecisionRestriction a b c x y z → UnitEvenOutputRestriction a b z → ParityRestriction a b c x y z → TriadicRestriction a b c x y z → CommonOrderGapRestriction a b c x y z → PrimePowerCommonGcdRestriction a b x y z → ConsecutivePowerRestriction a b c x y z → UnitOddInitialRestriction a b c x y z → a^x+b^y ≠ c^z






theorem original_producer_of_unit_odd_initial (h : ExclusaoResidualDescidaUnitOddInitial) :
    ATK.Termos.Beal.produtor :=
  original_producer_of_consecutive (by
    intro a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hp hQ4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap hGcd hCons hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hp hQ4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap hGcd hCons
      (unit_odd_initial_restriction_of_solution hc hz hEq) hEq)

theorem replay_original_fecha (h : ExclusaoResidualDescidaUnitOddInitial) :
    ATK.Conditional.Beal.BealConjecture :=
  ATK.Termos.Beal.fecha (original_producer_of_unit_odd_initial h)

#print axioms unit_odd_initial_restriction_of_solution
#print axioms original_producer_of_unit_odd_initial
#print axioms replay_original_fecha
end ATK.BealUnitOddInitialSupport
