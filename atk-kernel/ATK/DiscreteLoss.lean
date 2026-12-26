import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace ATK.DiscreteLoss
noncomputable def loss (d e : ℝ) : ℝ := (d-e)/d
theorem step (d e : ℝ) (hd : d ≠ 0) : e = d*(1-loss d e) := by
  unfold loss
  field_simp [hd] <;> ring
theorem product_reconstruction (D : ℕ → ℝ) (hp : ∀ n, D n ≠ 0) (N : ℕ) :
    D N = D 0 * ∏ n ∈ Finset.range N, (1-loss (D n) (D (n+1))) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    exact step (D n) (D (n+1)) (hp n)
end ATK.DiscreteLoss
#print axioms ATK.DiscreteLoss.step
#print axioms ATK.DiscreteLoss.product_reconstruction
