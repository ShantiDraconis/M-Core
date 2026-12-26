import ATK.D256Tail.GramApproximation
open Finset Matrix
namespace ATK.D256Tail
open ATK.Conditional.Riemann (DN)
open ATK.GramBaezDuarte (G b ip rhoL chiL)
open ATK.OmegaGramRho (quad)
noncomputable def approxG (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => gramApprox (i.val+1) (j.val+1) (Nat.lcm (i.val+1) (j.val+1))

theorem entry_uniform_error {N : ℕ} (i j : Fin N) :
    |G N i j - approxG N i j| ≤ (1:ℝ)/10^16 := by
  have h := gram_matrix_approx_error i j
  dsimp at h
  unfold approxG
  refine h.trans ?_
  have hp : (1:ℝ) ≤ (Nat.lcm (i.val+1) (j.val+1):ℕ) := by
    exact_mod_cast (Nat.lcm_pos (Nat.succ_pos i.val) (Nat.succ_pos j.val))
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  linarith

theorem quadratic_envelope {N : ℕ} (c : Fin N → ℝ) :
    quad (G N) c ≤ quad (approxG N) c + (∑ i, |c i|)^2/10^16 := by
  have he : quad (G N) c - quad (approxG N) c =
      ∑ i : Fin N, ∑ j : Fin N, c i * c j * (G N i j - approxG N i j) := by
    unfold quad
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => by ring
  have hsum : (∑ i : Fin N, ∑ j : Fin N, c i * c j * (G N i j - approxG N i j)) ≤
      ∑ i : Fin N, ∑ j : Fin N, |c i| * |c j| * ((1:ℝ)/10^16) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    calc
      _ ≤ |c i * c j * (G N i j - approxG N i j)| := le_abs_self _
      _ = |c i| * |c j| * |G N i j - approxG N i j| := by rw [abs_mul,abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (entry_uniform_error i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hs : (∑ i : Fin N, ∑ j : Fin N, |c i| * |c j| * ((1:ℝ)/10^16)) =
      (∑ i, |c i|)^2/10^16 := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul, pow_two]
    ring
  rw [hs, ← he] at hsum
  linarith

theorem DN_le_quadratic_envelope {N : ℕ} (c : Fin N → ℝ) :
    DN N ≤ 1 - 2 * (∑ i, b N i * c i) + quad (approxG N) c +
      (∑ i, |c i|)^2/10^16 := by
  have h := ATK.GramBaezDuarte.DN_le c
  rw [← ATK.GramBaezDuarte.err_eq,ATK.OmegaGramRho.err_expand,
    ATK.GramBaezDuarte.ip_chi,ATK.GramBaezDuarte.gram_eq,ATK.GramBaezDuarte.bvec_eq] at h
  linarith [quadratic_envelope c]

#print axioms entry_uniform_error
#print axioms quadratic_envelope
#print axioms DN_le_quadratic_envelope
end ATK.D256Tail
