import ATK.Oraculo.LEGIMathBlocks20261231
import ATK.BealAllPrimeStrict20261231

namespace ATK.Oraculo.LEGI
open ATK.Termos ATK.BealFermatDescent ATK.BealOddPrimeSumChannel ATK.BealPrimePowerChannel ATK.BealTwoAdicDifference

/-- Only propositions actually inhabited by certified terms. These
are independent inputs and exclusions, not the eleven universal leaves. -/
structure UnconditionalInputs : Prop where
  rhBridge : ATK.Conditional.Riemann.BaezDuarteCriterion
  nsBridge : NS.ponteB3 ATK.LigacaoNS.modeloNS
  cookLevin : ATK.Conditional.PvsNP.CookLevin ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT
  mordellWeil : ATK.LigacaoBSD.MordellWeil
  oddQuarticEvenCubic :
    ∀ a b c u v w : ℕ, 0<a → 0<b → 0<c → 0<u → 0<v → 0<w →
      a%2=1 → a.Coprime b → 2∣v → 2∣w → a^(4*u)+b^(3*v)≠c^(3*w)
  sumNoChannel :
    ∀ a b c p q : ℕ, p.Prime → Odd p → 2<q → 0<a → 0<b → 0<c → a.Coprime b →
      (∀ l : ℕ, l.Prime → l∣c → l≠p → ¬p∣l-1) → a^p+b^p≠c^q
  sumPrimePowerOutput :
    ∀ a b p q k : ℕ, p.Prime → Odd p → 2<q → 0<a → 0<b → a.Coprime b →
      a^p+b^p≠(p^k)^q
  sumChannel :
    ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 2<z → a.Coprime b →
      a^x+b^y=c^z → SumPrimeRestriction c x y
  allPrimePowerChannels :
    ∀ a b c x y z : ℕ, 0<a → 0<b → 0<c → 0<x → 0<y → 2<z → a.Coprime b →
      a^x+b^y=c^z → AllPrimePowerRestriction a b c x y z
  sumPowerNoChannel :
    ∀ a b c p q k : ℕ, p.Prime → Odd p → 2<q → 0<a → 0<b → 0<c → a.Coprime b →
      (∀ l : ℕ, l.Prime → l∣c → l≠p → ¬p^(k+1)∣l-1) →
      a^(p^(k+1))+b^(p^(k+1))≠c^q
  dyadicLayerSpectrum :
    ∀ a b c q K : ℕ, 0<a → 0<b → 0<q → a.Coprime b →
      a^q+b^(2^K)=c^(2^K) → DyadicSpectrum a K
  dyadicPrimePowerExclusion :
    ∀ p s b c q y z : ℕ, p.Prime → 0<b → 0<q → (p^s).Coprime b →
      8∣y → 8∣z → (p^s)^q+b^y≠c^z
  sixSixTwoExclusion :
    ∀ a b c x y z : ℕ, 6∣x → 6∣y → 2∣z → 0<a → 0<b → a^x+b^y≠c^z
  coprimePrecision :
    ∀ a b c x y z : ℕ, 0<x → 0<y → 0<z → a.Coprime b → a^x+b^y=c^z →
      ATK.BealCoprimeExponentPrecision.PrecisionRestriction a b c x y z
  unitOddEvenOutputExclusion :
    ∀ b c y z : ℕ, 0<b → Odd b → 2≤y → 2∣z → 1+b^y≠c^z
  unitPrimePowerEvenOutputExclusion :
    ∀ p k c y z : ℕ, p.Prime → 2<z → 2∣z → 1+(p^k)^y≠c^z
  parityRestriction :
    ∀ a b c x y z : ℕ, 3≤x → 3≤y → 3≤z → a^x+b^y=c^z →
      ATK.BealParity.ParityRestriction a b c x y z
  triadicRestriction :
    ∀ a b c x y z : ℕ, 2≤x → 2≤y → 2≤z → a^x+b^y=c^z →
      ATK.BealTriadic.TriadicRestriction a b c x y z
  commonOrderGapRestriction :
    ∀ a b c x y z : ℕ, 0<a → 0<b → a^x+b^y=c^z →
      ATK.BealPowerGapBounds.CommonOrderGapRestriction a b c x y z
  primePowerCommonGcdRestriction :
    ∀ a b c x y z : ℕ, 0<a → 0<b → 0<x → 0<y → a.Coprime b → a^x+b^y=c^z →
      ATK.BealCompositeDifference.PrimePowerCommonGcdRestriction a b x y z
  continuationSummability :
    ∀ (E : WeierstrassCurve ℚ) (F : ℂ → ℂ) (s : ℂ),
      ATK.LigacaoBSD.Continuacao E F → 3/2<s.re →
      LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) s

/-- A concrete unconditional inhabitant. No FolhasLEGI, conjecture, or
metadata proof is used in its construction. -/
theorem unconditionalInputs : UnconditionalInputs where
  rhBridge := ATK.BaezDuarteBridge.baezDuarteCriterion
  nsBridge := ATK.NSCriterio.criterio
  cookLevin := ATK.CookLevinNP.cookLevin
  mordellWeil := ATK.MordellWeilGeral.mordellWeil
  oddQuarticEvenCubic := fun _ _ _ _ _ _ => q4_odd_both_even_no_solution
  sumNoChannel := fun _ _ _ _ _ => no_sum_without_prime_channel
  sumPrimePowerOutput := fun _ _ _ _ _ => no_sum_prime_power_output
  sumChannel := fun _ _ _ _ _ _ => sum_prime_restriction_of_solution
  allPrimePowerChannels := fun _ _ _ _ _ _ => all_prime_power_restriction_of_solution
  sumPowerNoChannel := fun _ _ _ _ _ _ => no_sum_without_prime_power_channel
  dyadicLayerSpectrum := fun _ _ _ _ _ => dyadic_spectrum_of_difference
  dyadicPrimePowerExclusion := fun _ _ _ _ _ _ _ => difference_prime_power_base_excluded
  sixSixTwoExclusion := fun _ _ _ _ _ _ => no_solution_six_six_two_recovered
  coprimePrecision := fun _ _ _ _ _ _ => ATK.BealCoprimeExponentPrecision.precision_restriction_of_solution
  unitOddEvenOutputExclusion := fun _ _ _ _ => ATK.BealUnitEvenOutput.unit_odd_even_output_excluded
  unitPrimePowerEvenOutputExclusion := fun _ _ _ _ _ => ATK.BealUnitEvenOutput.unit_prime_power_even_output_excluded
  parityRestriction := fun _ _ _ _ _ _ => ATK.BealParity.parity_restriction_of_solution
  triadicRestriction := fun _ _ _ _ _ _ => ATK.BealTriadic.triadic_restriction_of_solution
  commonOrderGapRestriction := fun _ _ _ _ _ _ => ATK.BealPowerGapBounds.gap_restriction_of_solution
  primePowerCommonGcdRestriction := fun _ _ _ _ _ _ => ATK.BealCompositeDifference.prime_power_common_gcd_restriction_of_solution
  continuationSummability := fun _ _ s h hs => ATK.BSDContinuationSummability.summable_of_continuation h (s:=s) hs

/-- Integrates the real mathematical inputs with the original producer,
not by manufacturing a remaining terminal leaf. -/
theorem closedMathReal_of_remaining_TERMINAL
    {H : ATK.Conditional.Hodge.HodgeModel.{0,0}}
    {Y : ATK.Conditional.YangMills.YMModel.{0,0,0}}
    (O : OpenMathLEGI H Y) (B : KnownBridgesLEGI H Y) :
    ATK.ClosedMathReal.ClosedMathRealAlvo H Y :=
  closedMathReal_of_open_and_bridges O B

#print axioms unconditionalInputs
#print axioms closedMathReal_of_remaining_TERMINAL
end ATK.Oraculo.LEGI
