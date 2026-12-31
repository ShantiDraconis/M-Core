import ATK.YMFiniteMovingBlockRatio537

/-! Aggregate spectral certificates at one physical step. Every mesh may
choose its own finite collection of nonnegative block weights. Positive
total weight and the aggregate inequality imply one admissible block;
the original OS consumer receives only the two faithful base moments. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
open scoped InnerProductSpace BigOperators
namespace ATK.YMAggregateSpectral541
open ATK.OSTransferencia ATK.YMBlockRatioOS536
  ATK.YMContinuumSpectralSupport ATK.YMFiniteMovingBlockRatio537

/-- The aggregate residual cannot conceal a strictly positive residual
at every positively-weighted block. Zero weights make no assertion. -/
theorem exists_block_of_weighted_residual {a : ℕ→ℝ} {r : ℝ}
    (K : Finset ℕ) (b : ℕ→ℝ)
    (hb : ∀ k∈K, 0≤b k) (hp : ∃ k∈K, 0<b k)
    (hagg : (∑ k∈K, b k*a (k+1)) ≤ r*(∑ k∈K, b k*a k)) :
    ∃ k∈K, 0<b k ∧ a (k+1)≤r*a k := by
  classical
  by_contra! hf
  obtain ⟨j,hj,hjp⟩ := hp
  have hn : ∀ k∈K, 0≤b k*(a (k+1)-r*a k) := by
    intro k hk
    by_cases hz : b k=0
    · simp [hz]
    · exact mul_nonneg (hb k hk) (sub_nonneg.mpr (hf k hk ((hb k hk).lt_of_ne (Ne.symm hz))).le)
  have hjpos : 0<b j*(a (j+1)-r*a j) :=
    mul_pos hjp (sub_pos.mpr (hf j hj hjp))
  have hsum : 0 < ∑ k∈K, b k*(a (k+1)-r*a k) :=
    lt_of_lt_of_le hjpos (Finset.single_le_sum (fun k hk => hn k hk) hj)
  have he : (∑ k∈K, b k*(a (k+1)-r*a k)) =
      (∑ k∈K, b k*a (k+1))-r*(∑ k∈K,b k*a k) := by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    ring
  linarith only [hsum,he,hagg]

/-- Exact identity: contracting the weighted mesh-block matrix is
equivalent to weighting each eigenmode by its whole block polynomial.
This preserves every finite eigenmode, including zero eigenvalues. -/
theorem weighted_spectral_residual {I : Type*} [Fintype I] (w lam : I→ℝ)
    (K : Finset ℕ) (b : ℕ→ℝ) (r : ℝ) :
    (∑ k∈K, b k*(spectralMoment w lam (k+1)-r*spectralMoment w lam k)) =
      ∑ i, w i*(lam i-r)*(∑ k∈K,b k*lam i^k) := by
  classical
  unfold spectralMoment
  calc
    _ = ∑ k∈K,∑ i, (w i*(lam i-r))*(b k*lam i^k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_succ]
      ring
    _ = ∑ i,∑ k∈K, (w i*(lam i-r))*(b k*lam i^k) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

/-- Native gap consumer using only mesh-dependent aggregated spectral
residuals. No separate chosen block is required as producer input. -/
theorem os_gap_of_mesh_aggregated_blocks
    {V : Type*} [AddCommGroup V] [Module ℂ V] (D : DadosOS V)
    (m step : ℝ) (hm : 0≤m) (hstep : 0<step)
    (H : ℕ→Type*) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    (S : ∀ n, H n →L[ℂ] H n) (v : V→∀ n, H n)
    (a : ℕ→ℝ) (ha : ∀ n, 0<a n) (ha0 : Tendsto a atTop (𝓝 0))
    (I : ℕ→Type*) [∀ n, Fintype (I n)]
    (weights eigenvalues : ∀ _f : V, ∀ n, I n→ℝ)
    (hw : ∀ f n i, 0≤weights f n i) (hlam : ∀ f n i,0≤eigenvalues f n i)
    (hrep : ∀ f n k, ‖⟪v f n, ((S n)^(k*timeSample (a n) step)) (v f n)⟫_ℂ‖ =
      spectralMoment (weights f n) (eigenvalues f n) k)
    (δ : ℕ→ℝ) (hδ : ∀ n,0≤δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hagg : ∀ f n, ∃ (K : Finset ℕ) (b : ℕ→ℝ),
      (∀ k∈K,0≤b k) ∧ (∃ k∈K,0<b k) ∧
      (∑ k∈K,b k*spectralMoment (weights f n) (eigenvalues f n) (k+1)) ≤
      (Real.exp (-(m*(a n*(timeSample (a n) step : ℝ))))+δ n)*
        (∑ k∈K,b k*spectralMoment (weights f n) (eigenvalues f n) k))
    (hfaith0 : ∀ f,
      Tendsto (fun n => ⟪v f n, ((S n)^(0*timeSample (a n) step)) (v f n)⟫_ℂ)
        atTop (𝓝 (connected D f 0)))
    (hfaith1 : ∀ f,
      Tendsto (fun n => ⟪v f n, ((S n)^(1*timeSample (a n) step)) (v f n)⟫_ℂ)
        atTop (𝓝 (connected D f step)))
    (z : D.Hil) (hz : ⟪D.ι D.Ω,z⟫_ℂ=0) (t : ℝ) (ht : 0≤t) :
    ‖D.P t z‖ ≤ Real.exp (-(m*t))*‖z‖ := by
  apply os_gap_of_mesh_moving_blocks D m step hm hstep H S v a ha ha0 I weights eigenvalues
    hw hlam hrep δ hδ hδ0 _ hfaith0 hfaith1 z hz t ht
  intro f n
  obtain ⟨K,b,hb,hp,hK⟩ := hagg f n
  obtain ⟨k,hk,hkp,hl⟩ := exists_block_of_weighted_residual K b hb hp hK
  exact ⟨k,by rw [hrep,hrep]; exact hl⟩

#print axioms exists_block_of_weighted_residual
#print axioms weighted_spectral_residual
#print axioms os_gap_of_mesh_aggregated_blocks
end ATK.YMAggregateSpectral541
