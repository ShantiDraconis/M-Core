import ATK.BealInitialPrimePowerSector20261231
import ATK.BealTransversalCompleteConsumer20261231
namespace ATK.BealTransversalAllInitialConsumer
open scoped BigOperators
open ATK.BealSignedSumSpectrum ATK.BealDifferenceLight
open ATK.BealTransversalInitialConsumer
open ATK.BealUnitCompletePrimePower
open ATK.BealUnitOddInitialSupport ATK.BealConsecutivePowerDescent ATK.BealCompositeDifference
open ATK.BealPowerGapBounds
open ATK.BealFermatDescent ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference
open ATK.BealCoprimeExponentPrecision ATK.BealUnitEvenOutput ATK.BealParity ATK.BealTriadic
open ATK.BealResidual ATK.BealReduction

def AllInitialOrientationRestriction (a b c x y z : ℕ) : Prop :=
  2≤a → 2≤b → ∀ g h k : ℕ, Odd g →
    g∣x → g∣y → h∣y → h∣z → k∣x → k∣z →
    (Nat.gcd a (c^(z/h)-b^(y/h)) *
        (∏ i : ↥(oddPrimePowerDivisors h), (2*i.val+1))) *
    (Nat.gcd b (c^(z/k)-a^(x/k)) *
        (∏ i : ↥(oddPrimePowerDivisors k), (2*i.val+1))) *
    (Nat.gcd c (a^(x/g)+b^(y/g)) *
        (∏ i : ↥(signedOddPrimePowerDivisors g), (2*i.val+1))) ≤ a*b*c

def InitialPrimePowerRestriction (a b c x y z : ℕ) : Prop :=
  (2≤a → 2≤b → ∀ l s p : ℕ, l.Prime → p.Prime → Odd p → p∣x → p∣y → c≠l^s) ∧
  (2≤b → ∀ l s p : ℕ, a=l^s → l.Prime → p.Prime → Odd p → p∣y → p∣z →
    c^(z/p)-b^(y/p)=1 ∧ p∣l-1 ∧ 2*p+1≤l) ∧
  (2≤a → ∀ l s p : ℕ, b=l^s → l.Prime → p.Prime → Odd p → p∣x → p∣z →
    c^(z/p)-a^(x/p)=1 ∧ p∣l-1 ∧ 2*p+1≤l)

theorem new_restrictions_of_solution {a b c x y z : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hx : 2<x) (hy : 2<y) (hz : 2<z)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (he : a^x+b^y=c^z) :
    AllInitialOrientationRestriction a b c x y z ∧ InitialPrimePowerRestriction a b c x y z := by
  constructor
  · intro ha' hb' g h k hg hgx hgy hhy hhz hkx hkz
    exact actual_three_initial_gcd_product ha' hb' hc (by omega) (by omega) (by omega)
      hab hac hbc hg hgx hgy hhy hhz hkx hkz he
  · refine ⟨?_,?_,?_⟩
    · intro ha' hb' l s p hl hp hpo hpx hpy hc'
      exact actual_prime_power_output_common_odd_exclusion ha' hb' (by omega) (by omega) (by omega)
        hc' hl hp hpo hpx hpy hab he
    · intro hb' l s p ha' hl hp hpo hpy hpz
      exact actual_prime_power_difference_parameters ha' hl hb' (by omega) (by omega) (by omega)
        hp hpo hpy hpz hab hbc he
    · intro ha' l s p hb' hl hp hpo hpx hpz
      exact actual_prime_power_difference_parameters (a:=b) (b:=a) (c:=c) (x:=y) (y:=x) (z:=z) hb' hl ha' (by omega) (by omega) (by omega)
        hp hpo hpx hpz hab.symm hac (by rw [add_comm]; exact he)

def ExclusaoResidualAllInitialOrientations : Prop :=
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
    SixSixTwoExclusion x y z → PrecisionRestriction a b c x y z → UnitEvenOutputRestriction a b z → ParityRestriction a b c x y z → TriadicRestriction a b c x y z → CommonOrderGapRestriction a b c x y z → PrimePowerCommonGcdRestriction a b x y z → ConsecutivePowerRestriction a b c x y z → UnitOddInitialRestriction a b c x y z → UnitOppositePrimePowerRestriction a b → InitialProductRestriction a b c x y → CrossValuationRestriction a b c x y z → AllInitialOrientationRestriction a b c x y z → InitialPrimePowerRestriction a b c x y z → a^x+b^y ≠ c^z







theorem original_producer_all_initial (h : ExclusaoResidualAllInitialOrientations) :
    ATK.Termos.Beal.produtor :=
  ATK.BealTransversalInitialConsumer.original_producer_complete (by
    intro a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hp hQ4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap hGcd hCons hInit hUnitPow hP hR hEq
    have hac := coprime_ac_de_ab (by omega : 0<x) (by omega : 0<z) hEq hab
    have hbc := coprime_bc_de_ab (by omega : 0<y) (by omega : 0<z) hEq hab
    obtain ⟨hI,hPP⟩ := new_restrictions_of_solution ha hb hc hx hy hz hab hac hbc hEq
    exact h a b c x y z ha hb hc hx hy hz h3 h4 h442 h424 h244 hab hp hQ4 he ht ho hf hel hup hls hu hr hOdd hOut hPow hDy h662 hPrec hUnit hParity hTri hGap hGcd hCons hInit
      hUnitPow hP hR hI hPP hEq)

theorem replay_original_fecha_all_initial (h : ExclusaoResidualAllInitialOrientations) :
    ATK.Conditional.Beal.BealConjecture :=
  ATK.Termos.Beal.fecha (original_producer_all_initial h)

#print axioms new_restrictions_of_solution
#print axioms original_producer_all_initial
#print axioms replay_original_fecha_all_initial
end ATK.BealTransversalAllInitialConsumer
