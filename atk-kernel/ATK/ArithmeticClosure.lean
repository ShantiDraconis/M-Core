import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace ATK.ArithmeticClosure

def residue (k n : ℕ) : ℕ := n % k

theorem scale_comp (f : ℕ → ℝ) (k l n : ℕ) :
    f ((n / k) / l) = f (n / (k*l)) := by
  rw [Nat.div_div_eq_div_mul]

theorem residue_period (k n : ℕ) :
    residue k (n+k) = residue k n := by
  simp [residue, Nat.add_mod]

theorem tail_uniqueness (a S : ℕ → ℝ)
    (h : ∀ n, a n = S n - S (n+1)) (hz : ∀ n, S n = 0) :
    ∀ n, a n = 0 := by
  intro n
  rw [h n, hz n, hz (n+1), sub_self]

theorem finite_weight (n k : ℕ) (hk : 0 < k) (hn : 0 < n) :
    (1 : ℝ) / (k*n) - 1 / (k*(n+1)) =
      1 / (k*n*(n+1)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  field_simp <;> ring

end ATK.ArithmeticClosure
#print axioms ATK.ArithmeticClosure.scale_comp
#print axioms ATK.ArithmeticClosure.residue_period
#print axioms ATK.ArithmeticClosure.tail_uniqueness
#print axioms ATK.ArithmeticClosure.finite_weight
