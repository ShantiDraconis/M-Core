import Mathlib.RingTheory.PowerSeries.Inverse
import ATK.BSDLocalFactors

/-!
# Coefficients of the inverse local polynomials

These identities use the actual `PowerSeries.invOfUnit` from Mathlib.
They establish the formal power-series step, not the identification of
the rational prime with its local place in the global Euler product.
-/

namespace ATK.BSDLocalPowerSeries

open PowerSeries
open ATK.BSDLocalFactors

noncomputable def goodDenom (p : ℕ) (a : ℤ) : PowerSeries ℤ :=
  1 - C a * X + C (p : ℤ) * X ^ 2

noncomputable def badDenom (a : ℤ) : PowerSeries ℤ :=
  1 - C a * X

theorem coeff_good (p : ℕ) (a : ℤ) (k : ℕ) :
    coeff k (invOfUnit (goodDenom p a) 1) = goodCoeff p a k := by
  let f := invOfUnit (goodDenom p a) 1
  have hc : constantCoeff (goodDenom p a) = (↑(1 : ℤˣ) : ℤ) := by
    simp [goodDenom]
  have hmul : goodDenom p a * f = 1 := mul_invOfUnit _ _ hc
  have h0 : coeff 0 f = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_invOfUnit (goodDenom p a) 1
  refine goodCoeff_unique p a (fun n => coeff n f) h0 ?_ ?_ k
  · have h := congrArg (fun g : PowerSeries ℤ => coeff 1 g) hmul
    simp [goodDenom, sub_mul, add_mul, pow_two, mul_assoc, coeff_one, h0] at h
    omega
  · intro n
    have h := congrArg (fun g : PowerSeries ℤ => coeff ((n + 1) + 1) g) hmul
    simp [goodDenom, sub_mul, add_mul, pow_two, mul_assoc, coeff_one] at h
    change coeff ((n + 1) + 1) f = a * coeff (n + 1) f - (p : ℤ) * coeff n f
    omega

theorem coeff_bad (a : ℤ) (k : ℕ) :
    coeff k (invOfUnit (badDenom a) 1) = badCoeff a k := by
  let f := invOfUnit (badDenom a) 1
  have hc : constantCoeff (badDenom a) = (↑(1 : ℤˣ) : ℤ) := by
    simp [badDenom]
  have hmul : badDenom a * f = 1 := mul_invOfUnit _ _ hc
  change coeff k f = a ^ k
  induction k with
  | zero =>
    rw [pow_zero, coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_invOfUnit (badDenom a) 1
  | succ n ih =>
    have h := congrArg (fun g : PowerSeries ℤ => coeff (n + 1) g) hmul
    simp [badDenom, sub_mul, mul_assoc, coeff_one] at h
    rw [pow_succ, mul_comm]
    rw [← ih]
    omega

end ATK.BSDLocalPowerSeries

#print axioms ATK.BSDLocalPowerSeries.coeff_good
#print axioms ATK.BSDLocalPowerSeries.coeff_bad
