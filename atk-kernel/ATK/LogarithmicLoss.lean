import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace ATK.LogarithmicLoss
theorem lower (d e : ℝ) (he : 0 < e) (hed : e ≤ d) :
    1 - e/d ≤ Real.log (d/e) := by
  have hd : 0 < d := lt_of_lt_of_le he hed
  have h := Real.log_le_sub_one_of_pos (div_pos he hd)
  rw [Real.log_div (ne_of_gt he) (ne_of_gt hd)] at h
  rw [Real.log_div (ne_of_gt hd) (ne_of_gt he)]
  linarith
theorem upper (d e : ℝ) (he : 0 < e) (hed : e ≤ d) :
    Real.log (d/e) ≤ d/e - 1 :=
  Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le he hed) he)
theorem telescoping (D : ℕ → ℝ) (hp : ∀ n, 0 < D n) (N : ℕ) :
    (∑ n ∈ Finset.range N, Real.log (D n / D (n+1))) =
      Real.log (D 0 / D N) := by
  induction N with
  | zero => simp [ne_of_gt (hp 0)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Real.log_div (ne_of_gt (hp 0)) (ne_of_gt (hp n)),
        Real.log_div (ne_of_gt (hp n)) (ne_of_gt (hp (n+1))),
        Real.log_div (ne_of_gt (hp 0)) (ne_of_gt (hp (n+1)))]
    ring
end ATK.LogarithmicLoss
#print axioms ATK.LogarithmicLoss.lower
#print axioms ATK.LogarithmicLoss.upper
#print axioms ATK.LogarithmicLoss.telescoping
