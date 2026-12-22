import ATK.BaezDuarteBridge
import ATK.RiemannConcrete

open Filter Topology
namespace ATK.RHSU219
open ATK.Conditional.Riemann

/-- Exact signed deficit identity for any consecutive pair of blocks. -/
theorem signed_deficit (D L : ℕ → ℝ) (k : ℕ) :
    (L (k+1) - L k) * D k - L (k+1) * (D k - D (k+1)) =
      L (k+1) * D (k+1) - L k * D k := by ring

/-- Interpolation of bounded weighted block residuals. The concrete bound
    on the block sequence is a premise, not a certified arithmetic witness. -/
theorem interpolate (n : ℕ → ℕ) (B r : ℝ)
    (hB : 0 ≤ B)
    (hcover : ∀ N : ℕ, ∃ k : ℕ, n k ≤ N ∧ N ≤ n (k+1))
    (hr : ∀ k : ℕ, Real.log ((n (k+1) : ℝ) + 2) ≤ r * Real.log ((n k : ℝ) + 2))
    (hblock : ∀ k : ℕ, Real.log ((n k : ℝ) + 2) * DN (n k) ≤ B)
    (hr0 : 0 ≤ r) : UniformLogBound := by
  refine ⟨r * B, ?_⟩
  intro N
  obtain ⟨k, hk, hk'⟩ := hcover N
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hp : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith)
  have hcast : (N : ℝ) ≤ (n (k+1) : ℝ) := by exact_mod_cast hk'
  have hl : Real.log ((N : ℝ) + 2) ≤ Real.log ((n (k+1) : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  apply (le_div_iff₀ hp).2
  calc
    DN N * Real.log ((N : ℝ) + 2) ≤ DN (n k) * Real.log ((N : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right (ATK.RiemannConcrete.DN_antitone hk) hp.le
    _ ≤ DN (n k) * Real.log ((n (k+1) : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hl (DN_nonneg _)
    _ ≤ DN (n k) * (r * Real.log ((n k : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (hr k) (DN_nonneg _)
    _ = r * (Real.log ((n k : ℝ) + 2) * DN (n k)) := by ring
    _ ≤ r * B := mul_le_mul_of_nonneg_left (hblock k) hr0

end ATK.RHSU219

#print axioms ATK.RHSU219.signed_deficit
#print axioms ATK.RHSU219.interpolate
