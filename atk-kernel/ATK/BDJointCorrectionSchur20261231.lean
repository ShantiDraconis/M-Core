import ATK.BDSecondGlobalCorrection20261231

/-! Joint global optimization of both actual coefficient directions.
The Schur complement is proved positive from a concrete even block,
where the first direction vanishes and the second equals one. -/
namespace ATK.BDMobiusArithmetic

noncomputable def mutualTerm (N j : ℕ) : ℝ :=
  squareWave N (1+j)*squareWave (2*(N+1)-1) (1+j)*reciprocalWeight (1+j)

theorem mutualTerm_nonneg (N j : ℕ) : 0≤mutualTerm N j := by
  unfold mutualTerm
  exact mul_nonneg (mul_nonneg (squareWave_nonneg _ _) (squareWave_nonneg _ _))
    (reciprocalWeight_nonneg _)

theorem mutual_summable (N : ℕ) : Summable (mutualTerm N) := by
  apply reciprocalWeight_summable.of_norm_bounded
  intro j
  rw [Real.norm_eq_abs,abs_of_nonneg (mutualTerm_nonneg N j)]
  unfold mutualTerm
  have h := mul_le_mul (squareWave_le_one N (1+j))
    (squareWave_le_one (2*(N+1)-1) (1+j)) (squareWave_nonneg _ _) (by norm_num : (0:ℝ)≤1)
  rw [one_mul] at h
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (reciprocalWeight_nonneg _)

noncomputable def mutualA (N : ℕ) : ℝ := ∑' j : ℕ, mutualTerm N j

theorem secondB_difference (N : ℕ) (v u : ℝ) :
    secondB N v = secondB N u + (v-u)*mutualA N := by
  have he (j : ℕ) : secondCrossTerm N v j =
      secondCrossTerm N u j + (v-u)*mutualTerm N j := by
    unfold secondCrossTerm mutualTerm
    rw [two_global_direction,two_global_direction]
    ring
  unfold secondB mutualA
  simp_rw [he]
  rw [Summable.tsum_add (secondCross_summable N u)
    ((mutual_summable N).mul_left (v-u)),tsum_mul_left]

noncomputable def schurEnergy (N : ℕ) (c : ℝ) : ℝ :=
  ∑' j : ℕ, (squareWave (2*(N+1)-1) (1+j)-c*squareWave N (1+j))^2*reciprocalWeight (1+j)

theorem schur_term (N j : ℕ) (c : ℝ) :
    (squareWave (2*(N+1)-1) (1+j)-c*squareWave N (1+j))^2*reciprocalWeight (1+j) =
      directionTerm (2*(N+1)-1) j + (-2*c)*mutualTerm N j+c^2*directionTerm N j := by
  unfold directionTerm mutualTerm
  ring

theorem schur_summable (N : ℕ) (c : ℝ) :
    Summable (fun j : ℕ => (squareWave (2*(N+1)-1) (1+j)-
      c*squareWave N (1+j))^2*reciprocalWeight (1+j)) := by
  simp_rw [schur_term]
  exact (((direction_summable _).add ((mutual_summable N).mul_left (-2*c))).add
    ((direction_summable N).mul_left (c^2)))

theorem schurEnergy_quadratic (N : ℕ) (c : ℝ) :
    schurEnergy N c = globalA (2*(N+1)-1)-2*c*mutualA N+c^2*globalA N := by
  unfold schurEnergy globalA mutualA
  simp_rw [schur_term]
  have ha := direction_summable (2*(N+1)-1)
  have hb := (mutual_summable N).mul_left (-2*c)
  have hc := (direction_summable N).mul_left (c^2)
  rw [Summable.tsum_add (ha.add hb) hc,Summable.tsum_add ha hb,tsum_mul_left,tsum_mul_left]
  ring

noncomputable def jointSchur (N : ℕ) : ℝ :=
  globalA (2*(N+1)-1)-(mutualA N)^2/globalA N

theorem jointSchur_exact (N : ℕ) :
    jointSchur N = schurEnergy N (mutualA N/globalA N) := by
  rw [schurEnergy_quadratic]
  unfold jointSchur
  have h := (globalA_pos N).ne'
  field_simp
  ring

/-- Nondegeneracy is witnessed by an actual reciprocal cell,
not a postulated positive Gram matrix. -/
theorem jointSchur_pos (N : ℕ) : 0<jointSchur N := by
  rw [jointSchur_exact]
  unfold schurEnergy
  apply (schur_summable N (mutualA N/globalA N)).tsum_pos
    (fun j => mul_nonneg (sq_nonneg _) (reciprocalWeight_nonneg _)) (2*(N+1)-1)
  rw [show 1+(2*(N+1)-1)=2*(N+1) by omega]
  have h1 := squareWave_on_block N 2 (2*(N+1)) le_rfl (by omega)
  norm_num at h1
  have h2 := squareWave_at_start (2*(N+1)-1)
  rw [show 2*(N+1)-1+1=2*(N+1) by omega] at h2
  rw [h1,h2]
  simpa using reciprocalWeight_pos (k := 2*(N+1)) (by omega)

/-- Uniform quantitative lower bound for the Schur complement using
the complete first inactive block of the original correction. -/
theorem jointSchur_even_block_lower (N : ℕ) :
    1/(6*((N:ℝ)+1)) ≤ jointSchur N := by
  let a := 2*(N+1)
  let b := 3*(N+1)
  let c := mutualA N/globalA N
  have ha : 0<a := by dsimp [a]; omega
  have hb : a≤b := by dsimp [a,b]; omega
  let f : ℕ → ℝ := fun j => (squareWave (2*(N+1)-1) (1+j) - c*squareWave N (1+j))^2*reciprocalWeight (1+j)
  have hs := (schur_summable N c).sum_le_tsum (Finset.Ico (a-1) (b-1))
    (fun j hj => mul_nonneg (sq_nonneg _) (reciprocalWeight_nonneg _))
  change (∑ j ∈ Finset.Ico (a-1) (b-1), f j) ≤ schurEnergy N c at hs
  have he : (∑ j ∈ Finset.Ico (a-1) (b-1), f j) =
      ∑ k ∈ Finset.Ico a b, reciprocalWeight k := by
    rw [Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range]
    rw [show b-1-(a-1)=b-a by omega]
    apply Finset.sum_congr rfl
    intro j hj
    unfold f
    rw [show 1+(a-1+j)=a+j by omega]
    have h0 : 2*(N+1)≤a+j := by dsimp [a]; omega
    have h1 : a+j<3*(N+1) := by have := Finset.mem_range.mp hj; change a+j<b; omega
    have hW1 := squareWave_on_block N 2 (a+j) h0 (by omega)
    have hW2 := squareWave_on_block (2*(N+1)-1) 1 (a+j) (by omega) (by omega)
    norm_num at hW1 hW2
    rw [hW1,hW2]
    simp
  rw [he] at hs
  have hm := reciprocal_block_weight a b ha hb
  change (∑ k ∈ Finset.Ico a b, reciprocalWeight k) = _ at hm
  rw [hm] at hs
  have hc : 1/(6*((N:ℝ)+1)) = 1/(a:ℝ)-1/(b:ℝ) := by
    dsimp [a,b]
    push_cast
    have hN : (N:ℝ)+1≠0 := by positivity
    field_simp
    <;> ring
  rw [hc,jointSchur_exact]
  exact hs

theorem three_joint_completed (N : ℕ) (v w : ℝ) :
    threeEnergy N v w =
      twoEnergy N (optimalGlobal N) + 2*w*secondB N (optimalGlobal N) +
      w^2*jointSchur N +
      globalA N * (v-optimalGlobal N+w*mutualA N/globalA N)^2 := by
  rw [three_energy_quadratic, two_global_complete_square N v,
    two_global_optimal_exact, secondB_difference N v (optimalGlobal N)]
  unfold jointSchur
  have h := (globalA_pos N).ne'
  field_simp
  ring

noncomputable def jointW (N : ℕ) : ℝ := -secondB N (optimalGlobal N)/jointSchur N
noncomputable def jointV (N : ℕ) : ℝ := optimalGlobal N-jointW N*mutualA N/globalA N

theorem jointEnergy_exact (N : ℕ) :
    threeEnergy N (jointV N) (jointW N) =
      twoEnergy N (optimalGlobal N) - (secondB N (optimalGlobal N))^2/jointSchur N := by
  rw [three_joint_completed]
  unfold jointV
  have he : optimalGlobal N - jointW N * mutualA N / globalA N -
    optimalGlobal N + jointW N * mutualA N / globalA N = 0 := by ring
  rw [he]
  simp
  unfold jointW
  have h := (jointSchur_pos N).ne'
  field_simp
  ring

theorem jointEnergy_minimizer (N : ℕ) (v w : ℝ) :
    threeEnergy N (jointV N) (jointW N) ≤ threeEnergy N v w := by
  rw [jointEnergy_exact, three_joint_completed]
  have h := (jointSchur_pos N).ne'
  have hc : 2*w*secondB N (optimalGlobal N)+w^2*jointSchur N =
      -(secondB N (optimalGlobal N))^2/jointSchur N +
      jointSchur N*(w-jointW N)^2 := by
    unfold jointW
    field_simp
    ring
  have he : twoEnergy N (optimalGlobal N)+2*w*secondB N (optimalGlobal N)+w^2*jointSchur N =
      twoEnergy N (optimalGlobal N)+(2*w*secondB N (optimalGlobal N)+w^2*jointSchur N) := by ring
  rw [he,hc,neg_div]
  linarith [mul_nonneg (jointSchur_pos N).le (sq_nonneg (w-jointW N)),
    mul_nonneg (globalA_pos N).le (sq_nonneg (v-optimalGlobal N+w*mutualA N/globalA N))]

open ATK.Conditional.Riemann ATK.BDGlobalNativeImprovement

theorem native_joint_DN_upper (N : ℕ) :
    DN (4*(N+1)) ≤
      residualSq (N+1) (corrected N) -
        (((N:ℝ)+1)*globalB N^2)/Real.log 2 -
        (secondB N (optimalGlobal N))^2/jointSchur N := by
  have hn := concrete_DN_le_residualSq (4*(N+1)) (threeCoeff N (jointV N) (jointW N))
  rw [native_three_eq,jointEnergy_exact,← native_two_eq,native_improvement_log_two_exact] at hn
  exact hn

#print axioms mutualTerm_nonneg
#print axioms mutual_summable
#print axioms secondB_difference
#print axioms schur_term
#print axioms schur_summable
#print axioms schurEnergy_quadratic
#print axioms jointSchur_exact
#print axioms jointSchur_pos
#print axioms jointSchur_even_block_lower
#print axioms three_joint_completed
#print axioms jointEnergy_exact
#print axioms jointEnergy_minimizer
#print axioms native_joint_DN_upper
end ATK.BDMobiusArithmetic
