import ATK.BDJointCorrectionSchur20261231
import Mathlib.Tactic

/-! Exact sequential coordinate minimization of the native two-direction
Báez–Duarte residual. All mixed terms are retained. The contraction concerns
the excess above the joint minimum for a fixed N, not that minimum itself. -/
namespace ATK.BDMobiusArithmetic

noncomputable def adaptiveQuadratic (a b c x y : ℝ) : ℝ :=
  a*x^2 + 2*b*x*y + c*y^2

noncomputable def adaptiveX (a b y : ℝ) : ℝ := -b*y/a
noncomputable def adaptiveY (b c x : ℝ) : ℝ := -b*x/c

theorem adaptive_x_exact {a b c x y : ℝ} (ha : 0<a) :
    adaptiveQuadratic a b c x y -
      adaptiveQuadratic a b c (adaptiveX a b y) y =
    a * (x-adaptiveX a b y)^2 := by
  unfold adaptiveQuadratic adaptiveX
  field_simp [ne_of_gt ha]
  <;> ring

theorem adaptive_y_exact {a b c x y : ℝ} (hc : 0<c) :
    adaptiveQuadratic a b c x y -
      adaptiveQuadratic a b c x (adaptiveY b c x) =
    c * (y-adaptiveY b c x)^2 := by
  unfold adaptiveQuadratic adaptiveY
  field_simp [ne_of_gt hc]
  <;> ring

theorem adaptive_q_complete {a b c x y : ℝ} (ha : 0<a) :
    adaptiveQuadratic a b c x y =
    a*(x+b*y/a)^2 + (c-b^2/a)*y^2 := by
  unfold adaptiveQuadratic
  field_simp [ne_of_gt ha]
  <;> ring

theorem adaptive_q_nonneg {a b c x y : ℝ} (ha : 0<a)
    (hS : 0≤c-b^2/a) : 0≤adaptiveQuadratic a b c x y := by
  rw [adaptive_q_complete ha]
  positivity

noncomputable def adaptiveRatio (a b c : ℝ) := b^2/(a*c)

theorem adaptive_step_exact {a b c y : ℝ} (ha : 0<a) (hc : 0<c) :
    adaptiveQuadratic a b c (adaptiveX a b y)
        (adaptiveY b c (adaptiveX a b y)) =
      adaptiveRatio a b c * adaptiveQuadratic a b c (adaptiveX a b y) y := by
  unfold adaptiveQuadratic adaptiveX adaptiveY adaptiveRatio
  field_simp [ne_of_gt ha,ne_of_gt hc]
  <;> ring

theorem adaptive_step_le {a b c x y : ℝ} (ha : 0<a) (hc : 0<c) :
    adaptiveQuadratic a b c (adaptiveX a b y)
        (adaptiveY b c (adaptiveX a b y)) ≤
      adaptiveRatio a b c * adaptiveQuadratic a b c x y := by
  rw [adaptive_step_exact ha hc]
  apply mul_le_mul_of_nonneg_left _ (by unfold adaptiveRatio; positivity)
  have h := adaptive_x_exact (b:=b) (c:=c) (x:=x) (y:=y) ha
  linarith [mul_nonneg ha.le (sq_nonneg (x-adaptiveX a b y))]

noncomputable def nativeAdaptiveRatio (N : ℕ) : ℝ :=
  adaptiveRatio (globalA N) (mutualA N) (globalA (2*(N+1)-1))

theorem nativeAdaptiveRatio_nonneg (N : ℕ) : 0≤nativeAdaptiveRatio N := by
  unfold nativeAdaptiveRatio adaptiveRatio
  exact div_nonneg (sq_nonneg _) (mul_nonneg (globalA_pos N).le (globalA_pos _).le)

theorem nativeAdaptiveRatio_eq (N : ℕ) :
    nativeAdaptiveRatio N = 1-jointSchur N/globalA (2*(N+1)-1) := by
  unfold nativeAdaptiveRatio adaptiveRatio jointSchur
  field_simp [(globalA_pos N).ne', (globalA_pos (2*(N+1)-1)).ne']
  <;> ring

theorem nativeAdaptiveRatio_le (N : ℕ) : nativeAdaptiveRatio N ≤ 2/3 := by
  rw [nativeAdaptiveRatio_eq]
  have hC := globalA_pos (2*(N+1)-1)
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have hCupper : globalA (2*(N+1)-1) ≤ 1/(2*((N:ℝ)+1)) := by
    rw [secondA_exact]
    exact div_le_div_of_nonneg_right hlog (by positivity)
  have hS := jointSchur_even_block_lower N
  have h3 : globalA (2*(N+1)-1)/3 ≤ jointSchur N := by
    calc
      _ ≤ (1/(2*((N:ℝ)+1)))/3 := div_le_div_of_nonneg_right hCupper (by norm_num)
      _ = 1/(6*((N:ℝ)+1)) := by
        have hp : (N:ℝ)+1 ≠ 0 := by positivity
        field_simp [hp] <;> ring
      _ ≤ _ := hS
  have he : (1/3:ℝ) ≤ jointSchur N / globalA (2*(N+1)-1) := by
    apply (le_div_iff₀ hC).2
    linarith
  linarith

/-- Exact native excess as a quadratic in the displacement from the certified
joint optimum. No term is dropped and no new parameter is assumed. -/
theorem native_excess_quad (N : ℕ) (x y : ℝ) :
    threeEnergy N (jointV N+x) (jointW N+y) -
      threeEnergy N (jointV N) (jointW N) =
    adaptiveQuadratic (globalA N) (mutualA N) (globalA (2*(N+1)-1)) x y := by
  rw [three_joint_completed N (jointV N+x) (jointW N+y),
      three_joint_completed N (jointV N) (jointW N)]
  have h1 : jointV N+x-optimalGlobal N+(jointW N+y)*mutualA N/globalA N =
      x+y*mutualA N/globalA N := by unfold jointV; ring
  have h0 : jointV N-optimalGlobal N+jointW N*mutualA N/globalA N = 0 := by
    unfold jointV; ring
  have hB : secondB N (optimalGlobal N)+jointW N*jointSchur N = 0 := by
    unfold jointW
    field_simp [(jointSchur_pos N).ne']
    <;> ring
  rw [h1,h0]
  calc
    _ = jointSchur N*y^2 + globalA N*(x+y*mutualA N/globalA N)^2 := by
      linear_combination 2*y*hB
    _ = _ := by
      rw [adaptive_q_complete (globalA_pos N)]
      unfold jointSchur
      ring

noncomputable def nativeAdaptiveStep (N : ℕ) (p : ℝ×ℝ) : ℝ×ℝ :=
  let x := adaptiveX (globalA N) (mutualA N) p.2
  (x, adaptiveY (mutualA N) (globalA (2*(N+1)-1)) x)

noncomputable def nativeAdaptiveExcess (N : ℕ) (p : ℝ×ℝ) : ℝ :=
  threeEnergy N (jointV N+p.1) (jointW N+p.2) -
    threeEnergy N (jointV N) (jointW N)

theorem nativeAdaptiveExcess_nonneg (N : ℕ) (p : ℝ×ℝ) :
    0≤nativeAdaptiveExcess N p := by
  unfold nativeAdaptiveExcess
  exact sub_nonneg.mpr (jointEnergy_minimizer N _ _)

theorem nativeAdaptiveStep_contract (N : ℕ) (p : ℝ×ℝ) :
    nativeAdaptiveExcess N (nativeAdaptiveStep N p) ≤
      (2/3:ℝ)*nativeAdaptiveExcess N p := by
  have h : nativeAdaptiveExcess N (nativeAdaptiveStep N p) ≤
      nativeAdaptiveRatio N * nativeAdaptiveExcess N p := by
    unfold nativeAdaptiveExcess nativeAdaptiveRatio nativeAdaptiveStep
    rw [native_excess_quad, native_excess_quad]
    exact adaptive_step_le (globalA_pos N) (globalA_pos (2*(N+1)-1))
  exact h.trans (mul_le_mul_of_nonneg_right (nativeAdaptiveRatio_le N)
    (nativeAdaptiveExcess_nonneg N p))

noncomputable def nativeAdaptiveIter (N : ℕ) (p : ℝ×ℝ) : ℕ → ℝ×ℝ
  | 0 => p
  | n+1 => nativeAdaptiveStep N (nativeAdaptiveIter N p n)

theorem nativeAdaptiveIter_bound (N : ℕ) (p : ℝ×ℝ) (n : ℕ) :
    nativeAdaptiveExcess N (nativeAdaptiveIter N p n) ≤
      (2/3:ℝ)^n*nativeAdaptiveExcess N p := by
  induction n with
  | zero => simp [nativeAdaptiveIter]
  | succ n ih =>
    rw [nativeAdaptiveIter]
    calc
      _ ≤ (2/3:ℝ)*nativeAdaptiveExcess N (nativeAdaptiveIter N p n) :=
        nativeAdaptiveStep_contract N _
      _ ≤ (2/3:ℝ)*((2/3:ℝ)^n*nativeAdaptiveExcess N p) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

#print axioms adaptive_x_exact
#print axioms adaptive_y_exact
#print axioms adaptive_q_complete
#print axioms adaptive_q_nonneg
#print axioms adaptive_step_exact
#print axioms adaptive_step_le
#print axioms nativeAdaptiveRatio_nonneg
#print axioms nativeAdaptiveRatio_eq
#print axioms nativeAdaptiveRatio_le
#print axioms native_excess_quad
#print axioms nativeAdaptiveExcess_nonneg
#print axioms nativeAdaptiveStep_contract
#print axioms nativeAdaptiveIter_bound
end ATK.BDMobiusArithmetic
