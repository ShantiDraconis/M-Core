import Std
import Mathlib.NumberTheory.ArithmeticFunction.LFunction

/-!
# Bounds for the coefficients of the local Euler recurrences

The good factor gives the recurrence for `1 / (1 - a*T + p*T^2)`;
the bad factor is geometric. This file proves the arithmetic bound
from the trace bound. It does not identify these sequences with the
coefficients of Mathlib's `WeierstrassCurve.LFunction`.
-/

namespace ATK.BSDLocalFactors

def goodCoeff (p : Nat) (a : Int) : Nat → Int
  | 0 => 1
  | 1 => a
  | k + 2 => a * goodCoeff p a (k + 1) - (p : Int) * goodCoeff p a k

def badCoeff (a : Int) (k : Nat) : Int := a ^ k

private theorem budget (p : Nat) (hp : 2 ≤ p) :
    p * (p * p) + p ≤ (p * p) * (p * p) := by
  have hpos : 0 < p * p := Nat.mul_pos (by omega) (by omega)
  have hs : p ≤ p * (p * p) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (show 1 ≤ p * p by omega)
  calc
    p * (p * p) + p ≤ p * (p * p) + p * (p * p) := Nat.add_le_add_left hs _
    _ = (2 * p) * (p * p) := by rw [Nat.two_mul, Nat.add_mul]
    _ ≤ (p * p) * (p * p) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)

theorem goodCoeff_bound {p : Nat} {a : Int} (hp : 2 ≤ p) (ha : a.natAbs ≤ p)
    (k : Nat) : (goodCoeff p a k).natAbs ≤ p ^ (2 * k) := by
  let B := p * p
  have hbase : p ≤ B := by
    dsimp [B]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p (show 1 ≤ p by omega)
  have bounds (j : Nat) :
      (goodCoeff p a j).natAbs ≤ B ^ j ∧
      (goodCoeff p a (j + 1)).natAbs ≤ B ^ (j + 1) := by
    induction j with
    | zero => exact ⟨by simp [goodCoeff], by simpa [goodCoeff] using Nat.le_trans ha hbase⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      change (a * goodCoeff p a (j + 1) - (p : Int) * goodCoeff p a j).natAbs ≤ B ^ (j + 2)
      calc
        _ ≤ p * B ^ (j + 1) + p * B ^ j := by
          apply Nat.le_trans (Int.natAbs_sub_le _ _)
          rw [Int.natAbs_mul, Int.natAbs_mul]
          exact Nat.add_le_add (Nat.mul_le_mul ha ih.2)
            (Nat.mul_le_mul_left p ih.1)
        _ = B ^ j * (p * B + p) := by rw [Nat.pow_succ, Nat.mul_add]; ac_rfl
        _ ≤ B ^ j * (B * B) := Nat.mul_le_mul_left _ (budget p hp)
        _ = B ^ (j + 2) := by rw [Nat.pow_add, Nat.pow_two]
  simpa only [Nat.pow_mul, Nat.pow_two] using (bounds k).1

/-- Identification once the coefficient identities have been read from an Euler factor. -/
theorem goodCoeff_unique (p : Nat) (a : Int) (u : Nat → Int)
    (h0 : u 0 = 1) (h1 : u 1 = a)
    (hstep : ∀ j, u (j + 2) = a * u (j + 1) - (p : Int) * u j) (k : Nat) :
    u k = goodCoeff p a k := by
  have pair (j : Nat) : u j = goodCoeff p a j ∧ u (j + 1) = goodCoeff p a (j + 1) := by
    induction j with
    | zero => exact ⟨h0, h1⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      change u (j + 2) = a * goodCoeff p a (j + 1) - (p : Int) * goodCoeff p a j
      rw [hstep, ih.1, ih.2]
  exact (pair k).1

theorem badCoeff_bound {a : Int} (ha : a.natAbs ≤ 1) (k : Nat) :
    (badCoeff a k).natAbs ≤ 1 := by
  rw [badCoeff, Int.natAbs_pow]
  simpa using Nat.pow_le_pow_left ha k

theorem badCoeff_bound_primePower {p : Nat} {a : Int} (hp : 2 ≤ p)
    (ha : a.natAbs ≤ 1) (k : Nat) : (badCoeff a k).natAbs ≤ p ^ (2 * k) :=
  Nat.le_trans (badCoeff_bound ha k) (Nat.one_le_pow _ _ (by omega))

/-- An elementary estimate for the trace, given geometric bounds on the point count. -/
theorem trace_bound_from_point_count (p n : Nat) (hl : 1 ≤ n) (hu : n ≤ 2 * p + 1) :
    ((p : Int) + 1 - (n : Int)).natAbs ≤ p := by
  let a : Int := (p : Int) + 1 - (n : Int)
  change a.natAbs ≤ p
  by_cases h : 0 ≤ a
  · have e := Int.ofNat_natAbs_of_nonneg h
    omega
  · have hn : 0 ≤ -a := by omega
    have e := Int.ofNat_natAbs_of_nonneg hn
    rw [Int.natAbs_neg] at e
    omega

theorem goodCoeff_bound_from_point_count {p n : Nat} (hp : 2 ≤ p)
    (hl : 1 ≤ n) (hu : n ≤ 2 * p + 1) (k : Nat) :
    (goodCoeff p ((p : Int) + 1 - (n : Int)) k).natAbs ≤ p ^ (2 * k) :=
  goodCoeff_bound hp (trace_bound_from_point_count p n hl hu) k

end ATK.BSDLocalFactors

#print axioms ATK.BSDLocalFactors.goodCoeff_bound
#print axioms ATK.BSDLocalFactors.badCoeff_bound_primePower
#print axioms ATK.BSDLocalFactors.goodCoeff_unique
#print axioms ATK.BSDLocalFactors.trace_bound_from_point_count
#print axioms ATK.BSDLocalFactors.goodCoeff_bound_from_point_count

namespace ATK.BSDLocalFactors

theorem euler_multiplicative {ι : Type*}
    (q : ι → ℕ) (f : ι → PowerSeries ℤ)
    (hq : ∀ i, IsPrimePow (q i))
    (hf : ∀ i, (f i).constantCoeff = 1) :
    (ArithmeticFunction.eulerProduct
      (fun i => ArithmeticFunction.ofPowerSeries (q i) (f i))).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_eulerProduct _
    (fun i => ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
      (q i) (hq i) (f i) (hf i))

end ATK.BSDLocalFactors
#print axioms ATK.BSDLocalFactors.euler_multiplicative
