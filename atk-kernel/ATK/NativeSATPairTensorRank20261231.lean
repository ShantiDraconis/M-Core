import ATK.NativeSATContinuation20261231
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Exact nonseparable contraction of a submatrix of the native SAT function.
The entries use the actual CNF encoding, not a proxy problem. This proves
an exact separator-width lower bound for this partition, over any field.
It does NOT prove a runtime lower bound for unrestricted TM2 deciders:
the partitioned representation restriction is a separate premise.
-/
namespace ATK.NativeSATPairTensorRank20261231

open ATK.ModeloPNP ATK.NativeSATContinuation20261231

noncomputable def satPairMatrix (K : Type*) [Field K] (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) K := by
  classical
  exact fun a b => if assignmentPrefix a ++ assignmentPrefix b ∈ SAT then 1 else 0

theorem native_pair_matrix_exact_identity (K : Type*) [Field K] (n : ℕ) :
    satPairMatrix K n = 1 := by
  classical
  ext a b
  simp [satPairMatrix, assignment_pair_sat_iff, Matrix.one_apply]

theorem native_pair_rank_exact (K : Type*) [Field K] (n : ℕ) :
    (satPairMatrix K n).rank = 2^n := by
  classical
  rw [native_pair_matrix_exact_identity, Matrix.rank_one]
  simp [Fintype.card_fun]

theorem native_pair_contraction_width
    (K : Type*) [Field K] {n : ℕ} {S : Type*} [Fintype S]
    (A : Matrix (Fin n → Bool) S K) (B : Matrix S (Fin n → Bool) K)
    (h : A * B = satPairMatrix K n) :
    2^n ≤ Fintype.card S := by
  classical
  calc
    2^n = (satPairMatrix K n).rank := (native_pair_rank_exact K n).symm
    _ = (A * B).rank := by rw [h]
    _ ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card S := Matrix.rank_le_card_width A

/-- Even signed or complex summands with cancellation cannot reduce
the exact width below 2^n. No positivity or disjointness is assumed. -/
theorem native_pair_separable_sum_width
    (K : Type*) [Field K] {n : ℕ} {S : Type*} [Fintype S]
    (f : (Fin n → Bool) → S → K) (g : S → (Fin n → Bool) → K)
    (h : ∀ a b, ∑ s : S, f a s * g s b = satPairMatrix K n a b) :
    2^n ≤ Fintype.card S := by
  classical
  have hm : (Matrix.of f) * (Matrix.of g) = satPairMatrix K n := by
    ext a b
    simpa [Matrix.mul_apply] using h a b
  exact native_pair_contraction_width K (Matrix.of f) (Matrix.of g) hm

/-- The obstruction is sharp for this actual partition:
the assignment index itself gives a width-2^n exact contraction. -/
theorem native_pair_contraction_attained (K : Type*) [Field K] (n : ℕ) :
    ∃ (A B : Matrix (Fin n → Bool) (Fin n → Bool) K),
      A * B = satPairMatrix K n ∧ Fintype.card (Fin n → Bool) = 2^n := by
  classical
  refine ⟨1, 1, ?_, ?_⟩
  · simp [native_pair_matrix_exact_identity]
  · simp [Fintype.card_fun]

#print axioms native_pair_matrix_exact_identity
#print axioms native_pair_rank_exact
#print axioms native_pair_contraction_width
#print axioms native_pair_separable_sum_width
#print axioms native_pair_contraction_attained

end ATK.NativeSATPairTensorRank20261231
