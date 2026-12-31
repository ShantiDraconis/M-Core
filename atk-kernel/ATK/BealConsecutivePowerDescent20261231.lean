import ATK.BealCompositeDifferenceConsumer20261231

namespace ATK.BealConsecutivePowerDescent
open ATK.BealCompositeDifference ATK.BealUnitEvenOutput

/-- Exact reduction of an unbounded exponent family to two consecutive
prime-power/square configurations.  The two prime-power summands need
not have the same prime, nor the same exponent. -/
theorem common_order_coprime_prime_square_descends
    {p r s t x u v c q : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : 0 < s) (hx : 0 < x)
    (hq : 2≤q) (hnq : ¬p∣q) (hv : 0 < v)
    (hcop : (p^s).Coprime (r^t))
    (he : (p^s)^x+(r^t)^(q*u)=c^(q*(2*v))) :
    v=1 ∧ ((r^t)^u=3 ∧ c=2 ∨ (r^t)^u=8 ∧ c=3) := by
  have he' : (p^s)^x+((r^t)^u)^q=((c^v)^2)^q := by
    simp only [←pow_mul] at he ⊢
    rw [show t*u*q=t*(q*u) by ring, show v*2*q=q*(2*v) by ring]
    exact he
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
  have hn0 : 0<n := by omega
  rw [hn] at he' hnq
  have hgap := difference_prime_power_separation hp hs
    (pow_pos (pow_pos hr.pos _) _) hn0 (hcop.pow_right u) hnq he'
  have hbd := unit_prime_power_square_root_le_three hr
    (C:=c^v) (k:=t) (y:=u) (by omega : 1+(r^t)^u=(c^v)^2)
  have hc2 : 2≤c := by
    by_contra! h
    have hle := Nat.pow_le_pow_left (show c≤1 by omega) v
    simp only [one_pow] at hle
    have hle' := Nat.pow_le_pow_left hle 2
    simp only [one_pow] at hle'
    have hpos := pow_pos (pow_pos hr.pos t) u
    omega
  have hv1 : v=1 := by
    by_contra! h
    have h2 : 2≤v := by omega
    have h4 : 4≤c^v := by
      calc
        4=(2:ℕ)^2 := by decide
        _≤c^2 := Nat.pow_le_pow_left hc2 _
        _≤c^v := pow_le_pow_right₀ (by omega) h2
    omega
  rw [hv1,pow_one] at hgap hbd
  refine ⟨hv1,?_⟩
  have hc : c=2 ∨ c=3 := by omega
  rcases hc with h|h
  · rw [h] at hgap
    norm_num at hgap
    exact Or.inl ⟨by omega,h⟩
  · rw [h] at hgap
    norm_num at hgap
    exact Or.inr ⟨by omega,h⟩

theorem odd_common_order_square_descends
    {p r s t x u v c q : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : 0 < s) (hx : 0 < x)
    (hq : q.Prime) (hodd : Odd q) (hv : 0 < v)
    (hcop : (p^s).Coprime (r^t))
    (he : (p^s)^x+(r^t)^(q*u)=c^(q*(2*v))) :
    v=1 ∧ ((r^t)^u=3 ∧ c=2 ∨ (r^t)^u=8 ∧ c=3) := by
  have he' : (p^s)^x+((r^t)^u)^q=((c^v)^2)^q := by
    simp only [←pow_mul] at he ⊢
    rw [show t*u*q=t*(q*u) by ring, show v*2*q=q*(2*v) by ring]
    exact he
  obtain ⟨l,hl,hla,_,hlq⟩ :=
    ATK.BealPrimePowerChannel.difference_prime_power_support hq hodd hx
      (pow_pos hp.pos _) (pow_pos (pow_pos hr.pos _) _) (hcop.pow_right u)
      (show (p^s)^x+((r^t)^u)^(q^(0+1))=((c^v)^2)^(q^(0+1)) by simpa using he')
  have hpq : p≠q := (prime_eq_of_dvd_power hl hp hla) ▸ hlq
  have hnq : ¬p∣q := fun h => hpq (((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one)

  exact common_order_coprime_prime_square_descends hp hr hs hx hq.two_le hnq hv hcop he

/-- No primitive solution in this full unbounded sector with square
quotient exponent at least four or output base at least four. -/
theorem odd_common_order_even_quotient_exclusion
    {p r s t x u v c q : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : 0<s) (hx : 0<x)
    (hq : q.Prime) (hodd : Odd q) (hv : 0<v)
    (hcop : (p^s).Coprime (r^t))
    (hlarge : 2≤v ∨ 4≤c) :
    (p^s)^x+(r^t)^(q*u) ≠ c^(q*(2*v)) := by
  intro he
  obtain ⟨hv1,h⟩ := odd_common_order_square_descends hp hr hs hx hq hodd hv hcop he
  rcases h with h|h <;> rcases hlarge with hlarge|hlarge <;> omega

/-- The descent retains the exact prime and exponent of the complementary
base. There are no further base/exponent branches within this sector. -/
theorem odd_common_order_square_prime_signature
    {p r s t x u v c q : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : 0<s) (hx : 0<x)
    (hq : q.Prime) (hodd : Odd q) (hv : 0<v)
    (hcop : (p^s).Coprime (r^t))
    (he : (p^s)^x+(r^t)^(q*u)=c^(q*(2*v))) :
    v=1 ∧ (r=3 ∧ t*u=1 ∧ c=2 ∨ r=2 ∧ t*u=3 ∧ c=3) := by
  obtain ⟨hv1,h⟩ := odd_common_order_square_descends hp hr hs hx hq hodd hv hcop he
  refine ⟨hv1,?_⟩
  rcases h with ⟨hb,hc⟩|⟨hb,hc⟩
  · rw [←pow_mul] at hb
    have htu : t*u≠0 := by intro h; rw [h,pow_zero] at hb; omega
    have hd := dvd_pow_self r htu
    rw [hb] at hd
    have hr3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left hr.ne_one
    have ht1 : t*u=1 := Nat.pow_right_injective hr.two_le (by change r^(t*u)=r^1; rw [hb,pow_one,hr3])
    exact Or.inl ⟨hr3,ht1,hc⟩
  · rw [←pow_mul] at hb
    have htu : t*u≠0 := by intro h; rw [h,pow_zero] at hb; omega
    have hd := dvd_pow_self r htu
    rw [hb] at hd
    have hr2 := prime_eq_of_dvd_power hr (by decide : Nat.Prime 2) (k:=3) (by simpa using hd)
    have ht3 : t*u=3 := Nat.pow_right_injective hr.two_le (by change r^(t*u)=r^3; rw [hb,hr2])
    exact Or.inr ⟨hr2,ht3,hc⟩

#print axioms odd_common_order_square_prime_signature
#print axioms common_order_coprime_prime_square_descends
#print axioms odd_common_order_square_descends
#print axioms odd_common_order_even_quotient_exclusion
end ATK.BealConsecutivePowerDescent

namespace ATK.BealConsecutivePowerDescent
open ATK.BealCompositeDifference

def ConsecutivePowerRestriction (a b c x y z : ℕ) : Prop :=
  (∀ p r s t q u v : ℕ, p.Prime → r.Prime → 0<s → q.Prime → Odd q →
    0<v → a=p^s → b=r^t → y=q*u → z=q*(2*v) →
    v=1 ∧ (b^u=3 ∧ c=2 ∨ b^u=8 ∧ c=3)) ∧
  (∀ p r s t q u v : ℕ, p.Prime → r.Prime → 0<s → q.Prime → Odd q →
    0<v → b=p^s → a=r^t → x=q*u → z=q*(2*v) →
    v=1 ∧ (a^u=3 ∧ c=2 ∨ a^u=8 ∧ c=3))

theorem restriction_of_solution {a b c x y z : ℕ}
    (hx : 0<x) (hy : 0<y) (hcop : a.Coprime b)
    (he : a^x+b^y=c^z) : ConsecutivePowerRestriction a b c x y z := by
  constructor
  · intro p r s t q u v hp hr hs hq hodd hv ha hb hY hZ
    rw [ha,hb,hY,hZ] at he
    rw [ha,hb] at hcop
    rw [hb]
    exact odd_common_order_square_descends hp hr hs hx hq hodd hv hcop he
  · intro p r s t q u v hp hr hs hq hodd hv hb ha hX hZ
    rw [ha,hb,hX,hZ,add_comm] at he
    rw [ha,hb] at hcop
    rw [ha]
    exact odd_common_order_square_descends hp hr hs hy hq hodd hv hcop.symm he

#print axioms restriction_of_solution
end ATK.BealConsecutivePowerDescent

namespace ATK.BealConsecutivePowerDescent
open ATK.BealCompositeDifference
open ATK.BealPowerGapBounds
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentPrecision ATK.BealUnitEvenOutput ATK.BealParity ATK.BealTriadic

def ExclusaoResidualDescidaConsecutive : Prop :=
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
    SixSixTwoExclusion x y z → PrecisionRestriction a b c x y z → UnitEvenOutputRestriction a b z → ParityRestriction a b c x y z → TriadicRestriction a b c x y z → CommonOrderGapRestriction a b c x y z → PrimePowerCommonGcdRestriction a b x y z → ConsecutivePowerRestriction a b c x y z → a^x+b^y ≠ c^z





theorem original_producer_of_consecutive (h : ExclusaoResidualDescidaConsecutive) :
    ATK.Termos.Beal.produtor :=
  original_producer_of_composite_prime_power (by
    intro a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hp hQ4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap hGcd hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hp hQ4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap hGcd
      (restriction_of_solution (by omega) (by omega) hab hEq) hEq)

theorem replay_original_fecha (h : ExclusaoResidualDescidaConsecutive) :
    ATK.Conditional.Beal.BealConjecture :=
  ATK.Termos.Beal.fecha (original_producer_of_consecutive h)

#print axioms original_producer_of_consecutive
#print axioms replay_original_fecha
end ATK.BealConsecutivePowerDescent
