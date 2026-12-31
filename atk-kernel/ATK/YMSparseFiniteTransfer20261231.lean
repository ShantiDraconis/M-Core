import ATK.YMSparseTimeOS20261231
import ATK.YMContinuumSpectralSupport20261231

/-! Exact consumer of finite-volume transfer estimates and continuum
identification only at observable-dependent arbitrarily late physical
times. The cutoff sampler error remains explicit in the prior sampler
lemma; no continuum spectral measure, all-time identification or
all-power operator estimate is required. -/
open scoped InnerProductSpace
open Filter Topology
namespace ATK.YMSparseFiniteTransfer
open ATK.YMContinuumSpectralSupport

theorem os_gap_of_sparse_sampled_transfer_limits
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ATK.OSTransferencia.DadosOS V) (m : ℝ) (hm : 0≤m)
    (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    (S : ∀ n, H n →L[ℂ] H n) (v : ∀ _f : V, ∀ n, H n)
    (a : ℕ → ℝ) (ha : ∀ n, 0<a n) (ha0 : Tendsto a atTop (𝓝 0))
    (hsize : ∀ f : V, ∃ C : ℝ, 0≤C ∧ ∀ n, ‖v f n‖^2≤C)
    (hfamily : ∀ f : V, ∀ B : ℝ, 0≤B → ∃ u : ℝ, B≤u ∧
      (∀ n, ‖(S n)^(timeSample (a n) u)‖ ≤
        Real.exp (-(a n*m*(timeSample (a n) u : ℝ)))) ∧
      Tendsto (fun n => ⟪v f n, ((S n)^(timeSample (a n) u)) (v f n)⟫_ℂ)
        atTop (𝓝 (D.B f (D.S u f)-D.B f D.Ω*D.B D.Ω f)))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ=0) (t : ℝ) (ht : 0≤t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply ATK.YMSparseTimeOS.os_gap_of_arbitrarily_late_measurements D m hm _ w hw t ht
  intro f
  obtain ⟨C,hC,hv⟩ := hsize f
  refine ⟨C,hC,fun B => ?_⟩
  obtain ⟨u,hu,hpow,hfaithful⟩ := hfamily f (max B 0) (le_max_right _ _)
  have hu0 : 0≤u := (le_max_right _ _).trans hu
  refine ⟨u,(le_max_left _ _).trans hu,?_⟩
  have hleft := hfaithful.norm
  have hsample := timeSample_tendsto a ha ha0 hu0
  have hright : Tendsto (fun n => C*Real.exp (-(m*(a n*(timeSample (a n) u : ℝ)))))
      atTop (𝓝 (C*Real.exp (-(m*u)))) :=
    ((Real.continuous_exp.tendsto _).comp
      (((tendsto_const_nhds (x:=m)).mul hsample).neg)).const_mul C
  apply le_of_tendsto_of_tendsto' hleft hright
  intro n
  let k := timeSample (a n) u
  calc
    ‖⟪v f n, ((S n)^k) (v f n)⟫_ℂ‖ ≤ ‖v f n‖*‖((S n)^k) (v f n)‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖v f n‖*(‖(S n)^k‖*‖v f n‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖v f n‖^2*‖(S n)^k‖ := by ring
    _ ≤ C*Real.exp (-(a n*m*k)) := mul_le_mul (hv n) (hpow n) (norm_nonneg _) hC
    _ = C*Real.exp (-(m*(a n*(timeSample (a n) u : ℝ)))) := by
      dsimp [k]
      congr 2
      ring

#print axioms os_gap_of_sparse_sampled_transfer_limits
end ATK.YMSparseFiniteTransfer
