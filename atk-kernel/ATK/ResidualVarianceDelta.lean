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
    calc
      _ = ∑ m ∈ s, ((f m - a)^2 + 2 * (a-c) * (f m-a) + (a-c)^2) := by
        apply Finset.sum_congr rfl
        intro m hm
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [nsmul_eq_mul]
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

noncomputable def mean (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ m ∈ s, f m) / (s.card : ℝ)

theorem mean_centered (s : Finset ℕ) (f : ℕ → ℝ)
    (hs : s.Nonempty) : ∑ m ∈ s, (f m - mean s f) = 0 := by
  have hc : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hs))
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mean]
  field_simp
  <;> ring

theorem block_mean_obstruction (N : ℕ) (hN : 1 ≤ N)
    (f : ℕ → ℝ) (c : ℝ) :
    (∑ m ∈ Ico N (2*N), (f m - mean (Ico N (2*N)) f)^2) ≤
      4 * (N : ℝ)^2 *
        ∑ m ∈ Ico N (2*N), (f m - c)^2 / ((m : ℝ)*(m+1)) := by
  exact block_obstruction N hN f _ c
    (mean_centered _ f ⟨N, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩)

end ATK.ResidualVarianceDelta
#print axioms ATK.ResidualVarianceDelta.mean_centered
#print axioms ATK.ResidualVarianceDelta.block_mean_obstruction

#print axioms ATK.ResidualVarianceDelta.centered_le
#print axioms ATK.ResidualVarianceDelta.block_obstruction
