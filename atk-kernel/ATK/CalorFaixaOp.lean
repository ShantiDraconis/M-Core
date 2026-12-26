import ATK.CalorFaixaEscalar

open Polynomial Filter Topology Finset

namespace ATK.CalorFaixa

/-- `cos(aD)` truncado, com `s = a²`: `Σ_{j ≤ J} (−s)ʲ/(2j)! · D^{2j}`. -/
noncomputable def op (s : ℝ) (J : ℕ) (q : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ range (J + 1), ((-s) ^ j / ((2 * j).factorial : ℝ)) • derivative^[2 * j] q

/-- O mesmo como polinômio em `T = D²`. -/
noncomputable def phi (s : ℝ) (J : ℕ) : ℝ[X] := (psi J).comp (C (-s) * X)

theorem coeff_comp_C_mul_X (q : ℝ[X]) (a : ℝ) (r : ℕ) :
    (q.comp (C a * X)).coeff r = a ^ r * q.coeff r := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial k c =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow, coeff_monomial]
    by_cases h : r = k
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem natDegree_phi (s : ℝ) (J : ℕ) : (phi s J).natDegree < J + 1 := by
  rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
  intro r hr
  rw [phi, coeff_comp_C_mul_X, psi, finset_sum_coeff, Finset.sum_eq_zero, mul_zero]
  intro j hj
  rw [coeff_C_mul, coeff_X_pow, if_neg (by simp at hj; omega), mul_zero]

theorem coeff_phi (s : ℝ) (J j : ℕ) (hj : j < J + 1) :
    (phi s J).coeff j = (-s) ^ j / ((2 * j).factorial : ℝ) := by
  rw [phi, coeff_comp_C_mul_X, psi, finset_sum_coeff, Finset.sum_eq_single j]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl]; ring
  · intro b _ hb; rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hb), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

/-- `D²` como endomorfismo. -/
noncomputable def Dsq : Module.End ℝ ℝ[X] := (derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) ^ 2

theorem Dsq_pow_apply (i : ℕ) (q : ℝ[X]) : (Dsq ^ i) q = derivative^[2 * i] q := by
  rw [Dsq, ← pow_mul, Module.End.pow_apply]

theorem op_eq_aeval (s : ℝ) (J : ℕ) (q : ℝ[X]) : op s J q = aeval Dsq (phi s J) q := by
  rw [aeval_eq_sum_range' (natDegree_phi s J), LinearMap.sum_apply, op]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [LinearMap.smul_apply, Dsq_pow_apply, coeff_phi s J j (Finset.mem_range.mp hj)]

theorem iter_op_eq (s : ℝ) (J n : ℕ) (q : ℝ[X]) : (op s J)^[n] q = aeval Dsq (phi s J ^ n) q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, op_eq_aeval, pow_succ, map_mul, Module.End.mul_apply]
    -- aeval comuta
    have hc : Commute (aeval Dsq (phi s J)) (aeval Dsq (phi s J ^ n)) :=
      (Commute.all _ _).map (aeval Dsq)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, hc.eq]

theorem coeff_iter_op (s : ℝ) (J n : ℕ) (q : ℝ[X]) (k : ℕ) :
    ((op s J)^[n] q).coeff k =
      ∑ i ∈ range (q.natDegree + 1), (phi s J ^ n).coeff i * (derivative^[2 * i] q).coeff k := by
  rw [iter_op_eq]
  set N := (phi s J ^ n).natDegree + q.natDegree + 1
  rw [aeval_eq_sum_range' (n := N) (by omega), LinearMap.sum_apply, finset_sum_coeff]
  simp only [LinearMap.smul_apply, Dsq_pow_apply, coeff_smul, smul_eq_mul]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
  intro i _ hi
  simp only [Finset.mem_range, not_lt] at hi
  rw [iterate_derivative_eq_zero (by omega), coeff_zero, mul_zero]

theorem coeff_phi_pow (s : ℝ) (J n i : ℕ) : (phi s J ^ n).coeff i = (-s) ^ i * (psi J ^ n).coeff i := by
  rw [phi, ← pow_comp, coeff_comp_C_mul_X]

/-- **`cos(√(2λ/n) D)^n p → e^{−λD²}p`** coeficiente a coeficiente. -/
theorem tendsto_iter_op (l : ℝ) (J : ℕ) (hJ : 1 ≤ J) (q : ℝ[X]) (k : ℕ) :
    Tendsto (fun n : ℕ => ((op (2 * l / n) J)^[n] q).coeff k) atTop
      (𝓝 ((ATK.PolyaCalor.calorExato l q).coeff k)) := by
  have hcal : (ATK.PolyaCalor.calorExato l q).coeff k = ∑ i ∈ range (q.natDegree + 1),
      (-l) ^ i / i.factorial * (derivative^[2 * i] q).coeff k := by
    rw [ATK.PolyaCalor.calorExato, finset_sum_coeff]
    simp only [coeff_smul, smul_eq_mul]
  rw [hcal]
  simp only [coeff_iter_op]
  refine tendsto_finset_sum _ fun i _ => Tendsto.mul_const _ ?_
  have h := (tendsto_coeff_psi_pow J i hJ).const_mul ((-2 * l) ^ i)
  rw [show (-2 * l) ^ i * ((1 / 2 : ℝ) ^ i / i.factorial) = (-l) ^ i / i.factorial by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one_div, ← div_pow]; congr 2; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [coeff_phi_pow, show -(2 * l / n) = (-2 * l) / n by ring, div_pow]
  field_simp

end ATK.CalorFaixa

#print axioms ATK.CalorFaixa.tendsto_iter_op
