import Mathlib
import ATK.PolyaCalor

open Polynomial Filter Topology Finset

namespace ATK.CalorFaixa

/-- `χ = Σ_{j < J} Uʲ/(2j+2)!`, de modo que `cos`-truncado `Ψ = 1 + U·χ`. -/
noncomputable def chi (J : ℕ) : ℝ[X] := ∑ j ∈ range J, C (1 / ((2 * j + 2).factorial : ℝ)) * X ^ j

/-- `Ψ = Σ_{j < J+1} Uʲ/(2j)!`. -/
noncomputable def psi (J : ℕ) : ℝ[X] := ∑ j ∈ range (J + 1), C (1 / ((2 * j).factorial : ℝ)) * X ^ j

theorem psi_eq (J : ℕ) : psi J = 1 + X * chi J := by
  rw [psi, Finset.sum_range_succ', chi, Finset.mul_sum]
  simp only [Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring_nf

theorem chi_coeff_zero (J : ℕ) (hJ : 1 ≤ J) : (chi J).coeff 0 = 1 / 2 := by
  rw [chi, finset_sum_coeff]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hj), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem coeff_psi_pow (J n r : ℕ) (hn : r ≤ n) :
    ((psi J) ^ n).coeff r = ∑ m ∈ range (r + 1), (n.choose m : ℝ) * ((chi J) ^ m).coeff (r - m) := by
  rw [psi_eq, add_comm, add_pow, finset_sum_coeff]
  have h1 : ∀ m ∈ range (n + 1), ((X * chi J) ^ m * 1 ^ (n - m) * (n.choose m : ℝ[X])).coeff r =
      (n.choose m : ℝ) * (if m ≤ r then ((chi J) ^ m).coeff (r - m) else 0) := by
    intro m _
    rw [one_pow, mul_one, mul_pow, ← Polynomial.C_eq_natCast, mul_comm, coeff_C_mul,
      coeff_X_pow_mul']
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : r + 1 ≤ n + 1))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [if_pos (by simp at hm; omega)]
  · intro m _ hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [if_neg (by omega), mul_zero]

theorem tendsto_coeff_psi_pow (J r : ℕ) (hJ : 1 ≤ J) :
    Tendsto (fun n : ℕ => ((psi J) ^ n).coeff r / (n : ℝ) ^ r) atTop
      (𝓝 ((1 / 2 : ℝ) ^ r / r.factorial)) := by
  have hterm : ∀ m ∈ range (r + 1), Tendsto (fun n : ℕ => (n.choose m : ℝ) / (n : ℝ) ^ r *
      ((chi J) ^ m).coeff (r - m)) atTop
      (𝓝 (if m = r then (1 / 2 : ℝ) ^ r / r.factorial else 0)) := by
    intro m hm
    simp only [Finset.mem_range] at hm
    rcases Nat.lt_or_ge m r with hlt | hge
    · rw [if_neg hlt.ne]
      have h1 := ATK.PolyaCalor.tendsto_choose_div_pow m
      have h2 : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ (r - m)) atTop (𝓝 0) := by
        have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (0:ℝ)) le_rfl zero_lt_one
        have h3 : Tendsto (fun n : ℕ => ((n : ℝ) ^ (r - m))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop (by omega : r - m ≠ 0)).comp tendsto_natCast_atTop_atTop)
        simpa [one_div] using h3
      have h4 := (h1.mul h2).mul_const (((chi J) ^ m).coeff (r - m))
      rw [mul_zero, zero_mul] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have : (n : ℝ) ^ r = (n : ℝ) ^ m * (n : ℝ) ^ (r - m) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
    · have hm' : m = r := by omega
      subst hm'
      rw [if_pos rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero,
        chi_coeff_zero J hJ]
      have h1 := (ATK.PolyaCalor.tendsto_choose_div_pow m).mul_const ((1 / 2 : ℝ) ^ m)
      rw [show 1 / (m.factorial : ℝ) * (1 / 2) ^ m = (1 / 2) ^ m / m.factorial by ring] at h1
      exact h1
  have hsum := tendsto_finset_sum _ hterm
  rw [Finset.sum_ite_eq' (range (r + 1)) r, if_pos (Finset.mem_range.mpr (by omega))] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  rw [coeff_psi_pow J n r hn, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end ATK.CalorFaixa

#print axioms ATK.CalorFaixa.tendsto_coeff_psi_pow
