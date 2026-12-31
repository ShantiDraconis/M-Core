import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Source: HorizonPrime.lean at 9318690d5e. Replace axiomatic TimeP/TimeNP
and horizonLimit by explicit functions and state the valid numerical implications.
These functions are not complexity classes or an actual SAT lower bound. -/
namespace ATK.HorizonGrowthRepair

def SuperPolynomial (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∃ nₖ : ℕ, ∀ n : ℕ, n ≥ nₖ → f n > n^k

def PolynomialBound (g : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ n, g n ≤ n^c

theorem eventual_strict_separation {f g : ℕ → ℕ}
    (hf : SuperPolynomial f) (hg : PolynomialBound g) :
    ∃ N : ℕ, ∀ n ≥ N, g n < f n := by
  obtain ⟨c,hc⟩ := hg
  obtain ⟨N,hN⟩ := hf c
  exact ⟨N, fun n hn => (hc n).trans_lt (hN n hn)⟩

theorem no_global_real_domination {f g : ℕ → ℕ}
    (hf : SuperPolynomial f) (hg : PolynomialBound g) :
    ¬ ∃ (C : ℝ), ∀ n, (f n : ℝ) ≤ C * (g n : ℝ) := by
  rintro ⟨C,hC⟩
  obtain ⟨c,hc⟩ := hg
  obtain ⟨N,hN⟩ := hf (c+1)
  obtain ⟨m,hm⟩ := exists_nat_gt (max C 0)
  let n := max (max N m) 1
  have hnN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnm : m ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn1 : 1 ≤ n := le_max_right _ _
  have hnC : C < (n : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hm).trans_le (by exact_mod_cast hnm)
  have hng : (g n : ℝ) ≤ (n : ℝ)^c := by exact_mod_cast hc n
  have hnf : (n : ℝ)^(c+1) < (f n : ℝ) := by exact_mod_cast hN n hnN
  have hp : 0 < (n : ℝ)^c := pow_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hlt : C * (g n : ℝ) < (n : ℝ)^(c+1) := by
    by_cases h : 0 ≤ C
    · calc
        C * (g n : ℝ) ≤ C * (n : ℝ)^c := mul_le_mul_of_nonneg_left hng h
        _ < (n : ℝ) * (n : ℝ)^c := mul_lt_mul_of_pos_right hnC hp
        _ = _ := by rw [pow_succ, mul_comm]
    · have hn : C * (g n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (Nat.cast_nonneg _)
      exact hn.trans_lt (pow_pos (by exact_mod_cast (show 0 < n by omega)) _)
  exact (not_lt_of_ge (hC n)) (hlt.trans hnf)

def timeP (_ : ℕ) : ℕ := 1
def timeNP (n : ℕ) : ℕ := (n+1)^n

theorem timeP_polynomial : PolynomialBound timeP :=
  ⟨0, fun n => by simp [timeP]⟩

theorem timeNP_superPolynomial : SuperPolynomial timeNP := by
  intro k
  refine ⟨k+1, ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have h1 : n^k ≤ (n+1)^k := Nat.pow_le_pow_left (by omega) _
  have h2 : (n+1)^k < (n+1)^(k+1) := by
    rw [pow_succ]
    have hp := Nat.pow_pos (show 0 < n+1 by omega) (n := k)
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < n+1 by omega) hp
  have h3 : (n+1)^(k+1) ≤ (n+1)^n := Nat.pow_le_pow_right (by omega) hn
  exact h1.trans_lt (h2.trans_le h3)

theorem finite_coincidence : ∃ n : ℕ, timeNP n = timeP n :=
  ⟨0, rfl⟩

theorem finite_coincidence_compatible :
    ∃ f g : ℕ → ℕ, SuperPolynomial f ∧ PolynomialBound g ∧ ∃ n, f n = g n :=
  ⟨timeNP,timeP,timeNP_superPolynomial,timeP_polynomial,finite_coincidence⟩

-- A global numerical horizon constant cannot imply domination without a
-- faithful definition: this exact countermodel preserves growth assumptions.
theorem horizon_value_not_enough :
    ∃ (L : (ℕ → ℕ) → (ℕ → ℕ) → ℝ) (f g : ℕ → ℕ),
      L f g = 1 ∧ SuperPolynomial f ∧ PolynomialBound g ∧
      (∃ n, f n = g n) ∧ ¬ (∃ C : ℝ, ∀ n, (f n : ℝ) ≤ C * (g n : ℝ)) :=
  ⟨fun _ _ => 1,timeNP,timeP,rfl,timeNP_superPolynomial,timeP_polynomial,
    finite_coincidence,no_global_real_domination timeNP_superPolynomial timeP_polynomial⟩

end ATK.HorizonGrowthRepair

#print axioms ATK.HorizonGrowthRepair.eventual_strict_separation
#print axioms ATK.HorizonGrowthRepair.no_global_real_domination
#print axioms ATK.HorizonGrowthRepair.timeP_polynomial
#print axioms ATK.HorizonGrowthRepair.timeNP_superPolynomial
#print axioms ATK.HorizonGrowthRepair.finite_coincidence
#print axioms ATK.HorizonGrowthRepair.finite_coincidence_compatible
#print axioms ATK.HorizonGrowthRepair.horizon_value_not_enough
