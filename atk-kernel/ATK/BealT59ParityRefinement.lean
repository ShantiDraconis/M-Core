import ATK.BealT59ConductorRepair
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace ATK.BealT59ParityRefinement
open ATK.BealT59ConductorRepair ATK.BealCommonPrimeBoundary ATK.BealSpecificationRepair ATK.BealResidualPrimeRepair

/-- The only even reduced exponent is four, not two. -/
theorem reduced_even_eq_four {n : ℕ} (hn : T7ReducedExponent n) (h2 : 2 ∣ n) :
    n = 4 := by
  rcases (reduced_iff_allowed n).mp hn with rfl | ⟨hp,hp2⟩
  · rfl
  · have hp' := hp.eq_two_or_odd
    rcases hp' with rfl | h
    · omega
    · omega

/-- Sharpen the previous residual gcd ≤ 2 to the exact gcd = 1.
The mixed T59 candidate cannot have all three exponents even. -/
theorem exponent_gcd_eq_one (d : T59ResidualCandidate) :
    Nat.gcd d.x (Nat.gcd d.y d.z) = 1 := by
  let g := Nat.gcd d.x (Nat.gcd d.y d.z)
  have hle : g ≤ 2 := T59_exponent_gcd_le_two d
  have hx : g ∣ d.x := Nat.gcd_dvd_left _ _
  have hy : g ∣ d.y := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hz : g ∣ d.z := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hg0 : g ≠ 0 := by
    intro h
    rw [h] at hx
    have hz0 := Nat.zero_dvd.mp hx
    exact (by have := d.x_reduced.1; omega : d.x ≠ 0) hz0
  have hg2 : g ≠ 2 := by
    intro h
    rw [h] at hx hy hz
    exact d.notAllFour ⟨reduced_even_eq_four d.x_reduced hx,
      reduced_even_eq_four d.y_reduced hy,reduced_even_eq_four d.z_reduced hz⟩
  change g = 1
  omega

theorem fourth_mod16 (n : ℕ) : n^4 % 16 = if n % 2 = 0 then 0 else 1 := by
  rw [Nat.pow_mod]
  have h : n % 16 < 16 := Nat.mod_lt _ (by decide)
  have hmod : n % 16 % 2 = n % 2 := Nat.mod_mod_of_dvd _ (by decide)
  rw [← hmod]
  interval_cases (n % 16) <;> decide

theorem even_pow_mod4 {n p : ℕ} (hn : n % 2 = 0) (hp : 2 ≤ p) :
    n ^ p % 4 = 0 := by
  have h2 : 2 ∣ n := by omega
  obtain ⟨k,hk⟩ := h2
  obtain ⟨q,rfl⟩ : ∃ q, p = 2 + q := ⟨p-2,by omega⟩
  rw [pow_add,hk]
  have hd : 4 ∣ (2*k)^2 := ⟨k^2,by ring⟩
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)

/-- Two odd fourth powers cannot sum to an even-base power of exponent ≥ 2. -/
theorem no_odd_fourth_pair_even_pow {a b c p : ℕ}
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 0) (hp : 2 ≤ p) :
    a^4 + b^4 ≠ c^p := by
  have ha' : a^4 % 16 = 1 := by simp [fourth_mod16,ha]
  have hb' : b^4 % 16 = 1 := by simp [fourth_mod16,hb]
  have ha4 : a^4 % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd (a^4) (show 4 ∣ 16 by decide),ha']
  have hb4 : b^4 % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd (b^4) (show 4 ∣ 16 by decide),hb']
  intro h
  have hh := congrArg (· % 4) h
  rw [Nat.add_mod,ha4,hb4,even_pow_mod4 hc hp] at hh
  contradiction

/-- Material exclusion of the even-result subcase in the actual T59 family. -/
theorem T59_two_four_result_odd (d : T59ResidualCandidate)
    (hx : d.x = 4) (hy : d.y = 4) : ¬ 2 ∣ d.c := by
  intro hc
  have hh := d.exactlyOneEven
  unfold T12ExactlyOneEven T12Even at hh
  have ha : d.a % 2 = 1 := by omega
  have hb : d.b % 2 = 1 := by omega
  have hc' : d.c % 2 = 0 := by omega
  have hp : 2 ≤ d.z := by have := d.z_reduced.1; omega
  apply no_odd_fourth_pair_even_pow ha hb hc' hp
  simpa [hx,hy] using d.equation

end ATK.BealT59ParityRefinement

#print axioms ATK.BealT59ParityRefinement.reduced_even_eq_four
#print axioms ATK.BealT59ParityRefinement.exponent_gcd_eq_one
#print axioms ATK.BealT59ParityRefinement.fourth_mod16
#print axioms ATK.BealT59ParityRefinement.even_pow_mod4
#print axioms ATK.BealT59ParityRefinement.no_odd_fourth_pair_even_pow
#print axioms ATK.BealT59ParityRefinement.T59_two_four_result_odd
