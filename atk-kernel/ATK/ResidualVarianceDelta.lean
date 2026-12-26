import ATK.RotaNaoSuavizada

open Finset
namespace ATK.ResidualVarianceDelta

theorem centered_le (s : Finset ℕ) (f : ℕ → ℝ) (a c : ℝ)
    (h : ∑ m ∈ s, (f m - a) = 0) :
    (∑ m ∈ s, (f m - a)^2) ≤ ∑ m ∈ s, (f m - c)^2 := by
  have he : (∑ m ∈ s, (f m - c)^2) =
      (∑ m ∈ s, (f m - a)^2) +
      2 * (a - c) * (∑ m ∈ s, (f m - a)) +
      (s.card : ℝ) * (a - c)^2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_const, nsmul_eq_mul]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  rw [he, h]
  have hn : 0 ≤ (s.card : ℝ) * (a - c)^2 := by positivity
  linarith

theorem block_obstruction (N : ℕ) (hN : 1 ≤ N)
    (f : ℕ → ℝ) (a c : ℝ)
    (h : ∑ m ∈ Ico N (2*N), (f m - a) = 0) :
    (∑ m ∈ Ico N (2*N), (f m - a)^2) ≤
      4 * (N : ℝ)^2 *
        ∑ m ∈ Ico N (2*N), (f m - c)^2 / ((m : ℝ)*(m+1)) := by
  exact le_trans (centered_le _ f a c h)
    (ATK.RotaNaoSuavizada.bloco_cota N hN (fun m => f m - c))

end ATK.ResidualVarianceDelta

#print axioms ATK.ResidualVarianceDelta.centered_le
#print axioms ATK.ResidualVarianceDelta.block_obstruction
