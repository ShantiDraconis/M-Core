import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ATK.YMBlockRatioOS536

/-! Finite spectral moving-block gate. The block index may depend on the
lattice mesh and the observable; faithfulness is required only at time
zero and the fixed physical step. A positive mass parameter and actual
spectral/reconstruction identifications remain separate obligations. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
open scoped InnerProductSpace BigOperators
namespace ATK.YMFiniteMovingBlockRatio537
open ATK.OSTransferencia ATK.YMBlockRatioOS536 ATK.YMContinuumSpectralSupport

noncomputable def spectralMoment {I : Type*} [Fintype I]
    (w lam : I→ℝ) (k : ℕ) : ℝ := ∑ i, w i*lam i^k

theorem spectralMoment_nonnegative {I : Type*} [Fintype I]
    (w lam : I→ℝ) (hw : ∀ i,0≤w i) (hlam : ∀ i,0≤lam i) (k : ℕ) :
    0≤spectralMoment w lam k := by
  unfold spectralMoment
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (hlam i) _))

/-- Exact pairwise square identity, including eigenvalues equal to
zero and exact multiplicities. No division or spectral truncation. -/
theorem spectralMoment_cross_identity {I : Type*} [Fintype I]
    (w lam : I→ℝ) (k : ℕ) :
    (∑ i,∑ j, (w i*lam i^k)*(w j*lam j^k)*(lam i-lam j)^2) =
      2*(spectralMoment w lam k * spectralMoment w lam (k+2) -
         (spectralMoment w lam (k+1))^2) := by
  classical
  have he (i j : I) :
      (w i*lam i^k)*(w j*lam j^k)*(lam i-lam j)^2 =
        (w i*lam i^(k+2))*(w j*lam j^k) +
        (w i*lam i^k)*(w j*lam j^(k+2)) -
        2*((w i*lam i^(k+1))*(w j*lam j^(k+1))) := by
    simp only [pow_add,pow_one]
    ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  unfold spectralMoment
  ring

theorem spectralMoment_logconvex {I : Type*} [Fintype I]
    (w lam : I→ℝ) (hw : ∀ i,0≤w i) (hlam : ∀ i,0≤lam i) (k : ℕ) :
    (spectralMoment w lam (k+1))^2 ≤
      spectralMoment w lam k*spectralMoment w lam (k+2) := by
  have h : 0≤(∑ i,∑ j, (w i*lam i^k)*(w j*lam j^k)*(lam i-lam j)^2) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (mul_nonneg (hw i) (pow_nonneg (hlam i) _))
      (mul_nonneg (hw j) (pow_nonneg (hlam j) _))) (sq_nonneg _)
  rw [spectralMoment_cross_identity] at h
  linarith

/-- The chosen late block may vary arbitrarily with finite-volume mesh.
The finite spectral square identity brings each bound to its first
adjacent block before the physical limit is taken. Nonnegative mesh error δ
is retained explicitly and must converge to zero independently. -/
theorem os_gap_of_mesh_moving_blocks
    {V : Type*} [AddCommGroup V] [Module ℂ V] (D : DadosOS V)
    (m step : ℝ) (hm : 0≤m) (hstep : 0<step)
    (H : ℕ→Type*) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    (S : ∀ n, H n →L[ℂ] H n) (v : V→∀ n, H n)
    (a : ℕ→ℝ) (ha : ∀ n, 0<a n) (ha0 : Tendsto a atTop (𝓝 0))
    (I : ℕ→Type*) [∀ n, Fintype (I n)]
    (weights eigenvalues : ∀ _f : V, ∀ n, I n→ℝ)
    (hw : ∀ f n i, 0≤weights f n i) (hlam : ∀ f n i, 0≤eigenvalues f n i)
    (hrep : ∀ f n k, ‖⟪v f n, ((S n)^(k*timeSample (a n) step)) (v f n)⟫_ℂ‖ =
      spectralMoment (weights f n) (eigenvalues f n) k)
    (δ : ℕ→ℝ) (hδ : ∀ n, 0≤δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hblock : ∀ f n, ∃ k : ℕ,
      ‖⟪v f n, ((S n)^((k+1)*timeSample (a n) step)) (v f n)⟫_ℂ‖ ≤
        (Real.exp (-(m*(a n*(timeSample (a n) step : ℝ))))+δ n)*
        ‖⟪v f n, ((S n)^(k*timeSample (a n) step)) (v f n)⟫_ℂ‖)
    (hfaith0 : ∀ f,
      Tendsto (fun n => ⟪v f n, ((S n)^(0*timeSample (a n) step)) (v f n)⟫_ℂ)
        atTop (𝓝 (connected D f 0)))
    (hfaith1 : ∀ f,
      Tendsto (fun n => ⟪v f n, ((S n)^(1*timeSample (a n) step)) (v f n)⟫_ℂ)
        atTop (𝓝 (connected D f step)))
    (z : D.Hil) (hz : ⟪D.ι D.Ω,z⟫_ℂ=0) (t : ℝ) (ht : 0≤t) :
    ‖D.P t z‖ ≤ Real.exp (-(m*t))*‖z‖ := by
  apply os_gap_of_fixed_step_blocks D m step hm hstep _ z hz t ht
  intro f
  refine ⟨0,?_⟩
  have hfirst (n : ℕ) :
      ‖⟪v f n, ((S n)^(1*timeSample (a n) step)) (v f n)⟫_ℂ‖ ≤
        (Real.exp (-(m*(a n*(timeSample (a n) step : ℝ))))+δ n)*
        ‖⟪v f n, ((S n)^(0*timeSample (a n) step)) (v f n)⟫_ℂ‖ := by
    obtain ⟨k,hk⟩ := hblock f n
    rw [hrep,hrep] at hk ⊢
    exact first_ratio_le_of_block (add_nonneg (Real.exp_pos _).le (hδ n))
      (spectralMoment_nonnegative _ _ (hw f n) (hlam f n))
      (spectralMoment_logconvex _ _ (hw f n) (hlam f n)) k hk
  have hsample := timeSample_tendsto a ha ha0 hstep.le
  have hex : Tendsto (fun n => Real.exp (-(m*(a n*(timeSample (a n) step : ℝ)))))
      atTop (𝓝 (Real.exp (-(m*step)))) :=
    (Real.continuous_exp.tendsto _).comp (((tendsto_const_nhds (x:=m)).mul hsample).neg)
  have hexδ : Tendsto (fun n => Real.exp (-(m*(a n*(timeSample (a n) step : ℝ))))+δ n)
      atTop (𝓝 (Real.exp (-(m*step)))) := by simpa using hex.add hδ0
  have h := le_of_tendsto_of_tendsto' (hfaith1 f).norm (hexδ.mul (hfaith0 f).norm) hfirst
  simpa using h

#print axioms spectralMoment_nonnegative
#print axioms spectralMoment_cross_identity
#print axioms spectralMoment_logconvex
#print axioms os_gap_of_mesh_moving_blocks
end ATK.YMFiniteMovingBlockRatio537
