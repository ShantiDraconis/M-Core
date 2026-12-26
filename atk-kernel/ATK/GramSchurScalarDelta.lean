import ATK.GramSchur

namespace ATK.GramSchurScalarDelta

/-- Scalar variational lower bound, without matrix inversion. -/
theorem variational_lower (q b a : ℝ) (ha : 0 < a)
    (hv : ∀ t : ℝ, 2 * t * b - t^2 * a ≤ q) :
    b^2 / a ≤ q := by
  have h := hv (b / a)
  have he : 2 * (b / a) * b - (b / a)^2 * a = b^2 / a := by
    field_simp
    <;> ring
  rw [he] at h
  exact h

/-- Replace a positive denominator by a uniform upper bound. -/
theorem uniform_lower (q b a K : ℝ) (ha : 0 < a)
    (hK : a ≤ K) (hq : b^2 / a ≤ q) :
    b^2 / K ≤ q := by
  have hk : 0 < K := lt_of_lt_of_le ha hK
  apply le_trans _ hq
  exact (div_le_div_iff₀ hk ha).2
    (mul_le_mul_of_nonneg_left hK (sq_nonneg b))

open ATK.Conditional.Riemann (DN)

/-- Use the existing block convergence theorem with an explicit lower gain. -/
theorem rh_of_gain_lower (K : ℕ → ℕ) (a : ℕ → ℝ)
    (hg : ∀ j, a j * DN (K j) ≤ DN (K j) - DN (K (j+1)))
    (hd : Filter.Tendsto (fun J => ∑ j ∈ Finset.range J, a j)
      Filter.atTop Filter.atTop) : RiemannHypothesis := by
  apply ATK.GramSchur.rh_de_minorante_blocos K a _ hd
  intro j
  nlinarith [hg j]

end ATK.GramSchurScalarDelta

#print axioms ATK.GramSchurScalarDelta.variational_lower
#print axioms ATK.GramSchurScalarDelta.uniform_lower
#print axioms ATK.GramSchurScalarDelta.rh_of_gain_lower

namespace ATK.GramSchurScalarDelta
open Matrix Finset MeasureTheory Set
open ATK.Conditional.Riemann (rho DN)
open ATK.GramBaezDuarte (G gram_posDef integrable_rho_sq)
open ATK.GramSchur (sN uN vcol G_isUnit_det DN_succ sN_pos)

/-- Matrix inversion contributes a nonnegative quadratic term. -/
theorem schur_le_diag (N : ℕ) :
    sN N ≤ G (N+1) (Fin.last N) (Fin.last N) := by
  let w := (G N)⁻¹ *ᵥ vcol N
  have hw : G N *ᵥ w = vcol N := by
    dsimp [w]
    rw [mulVec_mulVec, mul_nonsing_inv _ (G_isUnit_det N), one_mulVec]
  have hq : 0 ≤ ATK.OmegaGramRho.quad (G N) w := (gram_posDef N).1 w
  have he : ATK.OmegaGramRho.quad (G N) w = w ⬝ᵥ (G N *ᵥ w) := by
    simp only [ATK.OmegaGramRho.quad,dotProduct,mulVec,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he,hw,dotProduct_comm] at hq
  unfold sN
  exact sub_le_self _ hq

/-- Elementary scale bound, not requiring the Vasyunin closed form. -/
theorem base_rho_norm_sq_le_two :
    (∫ t : ℝ in Ioi 0, rho 1 t * rho 1 t) ≤ 2 := by
  have hi : IntegrableOn (fun t => rho 1 t ^ 2) (Ioi 0) := integrable_rho_sq (by decide)
  simp_rw [← sq]
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hh : (∫ t : ℝ in Ioc 0 1, rho 1 t ^ 2) ≤ 1 := by
    calc
      _ ≤ ∫ _ : ℝ in Ioc 0 1, (1:ℝ) := by
        refine setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) ?_ measurableSet_Ioc ?_
        · exact integrableOn_const (by simp [Real.volume_Ioc])
        · intro t ht
          nlinarith [ATK.RiemannFaithful.rho_nonneg 1 t, ATK.RiemannFaithful.rho_le_one 1 t,
            mul_nonneg (ATK.RiemannFaithful.rho_nonneg 1 t) (sub_nonneg.mpr (ATK.RiemannFaithful.rho_le_one 1 t))]
      _ = 1 := by simp [integral_const, Real.volume_Ioc]
  have ht : (∫ t : ℝ in Ioi 1, rho 1 t ^ 2) = 1 := by
    calc
      _ = ∫ t : ℝ in Ioi 1, t ^ (-2 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [ATK.GramBaezDuarte.rho_of_gt_one (by decide) ht]
        simp [Real.rpow_neg, Real.rpow_natCast, one_div, inv_pow]
      _ = 1 := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one]
        norm_num
  rw [ht]
  linarith

/-- The concrete Schur denominator is bounded by 2/(N+1). -/
theorem schur_le_two_div (N : ℕ) : sN N ≤ 2 / ((N:ℝ)+1) := by
  apply (schur_le_diag N).trans
  unfold G
  have hd : (0:ℝ) < (N:ℝ)+1 := by positivity
  have e : (fun t : ℝ => rho ((Fin.last N).val+1) t * rho ((Fin.last N).val+1) t)
      = fun t => (fun u => rho 1 u * rho 1 u) (((N:ℝ)+1)*t) := by
    funext t
    simp only [Fin.val_last, rho, Nat.cast_add, Nat.cast_one, one_mul]
  rw [e, integral_comp_mul_left_Ioi (fun u => rho 1 u * rho 1 u) 0 hd,
    mul_zero, smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right base_rho_norm_sq_le_two (inv_nonneg.mpr hd.le)

/-- Exact absolute gain has an unconditional scalar minorant. -/
theorem gain_lower_by_innovation (N : ℕ) :
    ((N:ℝ)+1) * (uN N)^2 / 2 ≤ DN N - DN (N+1) := by
  have h := uniform_lower ((uN N)^2 / sN N) (uN N) (sN N)
    (2 / ((N:ℝ)+1)) (sN_pos N) (schur_le_two_div N) le_rfl
  rw [DN_succ]
  have he : (uN N)^2 / (2 / ((N:ℝ)+1)) = ((N:ℝ)+1) * (uN N)^2 / 2 := by
    field_simp
  rw [he] at h
  linarith

#print axioms schur_le_diag
#print axioms base_rho_norm_sq_le_two
#print axioms schur_le_two_div
#print axioms gain_lower_by_innovation
end ATK.GramSchurScalarDelta

namespace ATK.GramSchurScalarDelta
open ATK.Conditional.Riemann (DN DN_nonneg)
open ATK.GramSchur (uN)
open Finset Filter Topology

/-- A concrete, denominator-free-in-Schur-minorant of relative gain. -/
noncomputable def weightedInnovation (N : ℕ) : ℝ :=
  ((N:ℝ)+1) * uN N ^ 2 / (2 * DN N)

theorem weightedInnovation_nonneg (N : ℕ) : 0 ≤ weightedInnovation N := by
  unfold weightedInnovation
  exact div_nonneg (by positivity) (mul_nonneg (by norm_num) (DN_nonneg N))

theorem weightedInnovation_relative_lower (N : ℕ) :
    weightedInnovation N * DN N ≤ DN N - DN (N+1) := by
  have hD := ATK.RelacionalDN.DN_pos N
  have he : weightedInnovation N * DN N = ((N:ℝ)+1) * uN N ^ 2 / 2 := by
    unfold weightedInnovation
    field_simp
  rw [he]
  exact gain_lower_by_innovation N

theorem rh_of_weightedInnovation_divergence
    (hd : Tendsto (fun J => ∑ n ∈ Finset.range J, weightedInnovation n) atTop atTop) :
    RiemannHypothesis :=
  rh_of_gain_lower id weightedInnovation (fun j => weightedInnovation_relative_lower j) hd

/-- The unnormalized gain cannot diverge: its finite sums are uniformly bounded. -/
theorem absolute_innovation_sum_le (J : ℕ) :
    (∑ n ∈ Finset.range J, (((n:ℝ)+1) * uN n ^ 2 / 2)) ≤ DN 0 - DN J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    linarith [gain_lower_by_innovation J]

theorem absolute_innovation_not_diverge :
    ¬ Tendsto (fun J => ∑ n ∈ Finset.range J, (((n:ℝ)+1) * uN n ^ 2 / 2)) atTop atTop := by
  intro h
  have hb : ∀ J, (∑ n ∈ Finset.range J, (((n:ℝ)+1) * uN n ^ 2 / 2)) ≤ DN 0 :=
    fun J => (absolute_innovation_sum_le J).trans (sub_le_self _ (DN_nonneg J))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (tendsto_atTop.mp h (DN 0 + 1))
  linarith [hJ J le_rfl,hb J]

#print axioms weightedInnovation_nonneg
#print axioms weightedInnovation_relative_lower
#print axioms rh_of_weightedInnovation_divergence
#print axioms absolute_innovation_sum_le
#print axioms absolute_innovation_not_diverge
end ATK.GramSchurScalarDelta
