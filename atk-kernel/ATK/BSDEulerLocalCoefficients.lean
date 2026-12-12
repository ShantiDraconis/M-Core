import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import ATK.BSDLocalPowerSeries

/-! Identifications at one place of Mathlib's actual elliptic-curve Euler factors. -/
namespace ATK.BSDEulerLocalCoefficients

open PowerSeries ATK.BSDLocalFactors ATK.BSDLocalPowerSeries

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (W : WeierstrassCurve K)

noncomputable abbrev residueCard : ℕ := Nat.card (IsLocalRing.ResidueField R)

noncomputable def trace : ℤ :=
  (residueCard R : ℤ) + 1 - ↑(Nat.card ((W.minimal R).reduction R).toAffine.Point)

theorem good_series (hg : (W.minimal R).HasGoodReduction R) (k : ℕ) :
    coeff k (W.localPowerSeries R) = goodCoeff (residueCard R) (trace R W) k := by
  have heq : W.localPolynomial R =
      1 - Polynomial.C (trace R W) * Polynomial.X +
        Polynomial.C (residueCard R : ℤ) * Polynomial.X ^ 2 := by
    simp only [WeierstrassCurve.localPolynomial, ite_eq_left hg, trace, residueCard]
  rw [WeierstrassCurve.localPowerSeries, heq]
  simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, goodDenom] using
      (coeff_good (residueCard R) (trace R W) k)

theorem split_series (hg : ¬ (W.minimal R).HasGoodReduction R)
    (hs : (W.minimal R).HasSplitMultiplicativeReduction R) (k : ℕ) :
    coeff k (W.localPowerSeries R) = badCoeff 1 k := by
  simpa [WeierstrassCurve.localPowerSeries, WeierstrassCurve.localPolynomial,
    hg, hs, badDenom] using coeff_bad 1 k

theorem nonsplit_series (hg : ¬ (W.minimal R).HasGoodReduction R)
    (hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R)
    (hm : (W.minimal R).HasMultiplicativeReduction R) (k : ℕ) :
    coeff k (W.localPowerSeries R) = badCoeff (-1) k := by
  simpa [WeierstrassCurve.localPowerSeries, WeierstrassCurve.localPolynomial,
    hg, hs, hm, badDenom] using coeff_bad (-1) k

theorem additive_series (hg : ¬ (W.minimal R).HasGoodReduction R)
    (hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R)
    (hm : ¬ (W.minimal R).HasMultiplicativeReduction R) (k : ℕ) :
    coeff k (W.localPowerSeries R) = badCoeff 0 k := by
  simpa [WeierstrassCurve.localPowerSeries, WeierstrassCurve.localPolynomial,
    hg, hs, hm, badDenom] using coeff_bad 0 k

theorem local_primePower (hq : 1 < residueCard R) (k : ℕ) :
    W.localEulerFactor R (residueCard R ^ k) = coeff k (W.localPowerSeries R) := by
  exact ArithmeticFunction.ofPowerSeries_apply_pow hq (W.localPowerSeries R) k

end ATK.BSDEulerLocalCoefficients

#print axioms ATK.BSDEulerLocalCoefficients.good_series
#print axioms ATK.BSDEulerLocalCoefficients.split_series
#print axioms ATK.BSDEulerLocalCoefficients.nonsplit_series
#print axioms ATK.BSDEulerLocalCoefficients.additive_series
#print axioms ATK.BSDEulerLocalCoefficients.local_primePower
