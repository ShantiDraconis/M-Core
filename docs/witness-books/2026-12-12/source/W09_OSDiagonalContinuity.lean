import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Topology
open scoped InnerProductSpace

namespace ShantiDraconis.WitnessBooks.YM

/-- The scalar diagonal limit for contractions implies strong convergence
on each vector where that scalar limit is known. This does not reconstruct
spatial symmetries or a four-dimensional quantum field. -/
theorem strong_from_diagonal_contraction
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {l : Filter ι} {u : ι → E} {v : E}
    (hcon : ∀ᶠ i in l, ‖u i‖ ≤ ‖v‖)
    (hdiag : Tendsto (fun i => (⟪v, u i⟫_ℂ).re) l (𝓝 (‖v‖ ^ 2))) :
    Tendsto u l (𝓝 v) := by
  have herror : Tendsto (fun i => 2 * (‖v‖ ^ 2 - (⟪v, u i⟫_ℂ).re)) l (𝓝 0) := by
    have hc1 : Tendsto (fun _ : ι => (2 : ℝ)) l (𝓝 (2 : ℝ)) := tendsto_const_nhds
    have hc2 : Tendsto (fun _ : ι => ‖v‖ ^ 2) l (𝓝 (‖v‖ ^ 2)) := tendsto_const_nhds
    simpa using hc1.mul (hc2.sub hdiag)
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  have hεsq : 0 < ε ^ 2 := by positivity
  have hsmall := herror.eventually (gt_mem_nhds hεsq)
  filter_upwards [hcon, hsmall] with i hi his
  have hsq : ‖v - u i‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 - (⟪v, u i⟫_ℂ).re) := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    change ‖v‖ ^ 2 - 2 * (⟪v, u i⟫_ℂ).re + ‖u i‖ ^ 2 ≤ _
    linarith [pow_le_pow_left₀ (norm_nonneg (u i)) hi 2]
  rw [dist_comm, dist_eq_norm]
  nlinarith [norm_nonneg (v - u i), hsq.trans_lt his]

/-- Extension from the dense images of observables to the completed
Hilbert space. Both contraction hypotheses hold for linear contractions. -/
theorem strong_from_dense_diagonal
    {ι X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {l : Filter ι} {A : ι → E → E} {r : X → E}
    (hdense : DenseRange r)
    (hnorm : ∀ i v, ‖A i v‖ ≤ ‖v‖)
    (hlip : ∀ i v w, dist (A i v) (A i w) ≤ dist v w)
    (hdiag : ∀ x, Tendsto (fun i => (⟪r x, A i (r x)⟫_ℂ).re)
      l (𝓝 (‖r x‖ ^ 2))) :
    ∀ v, Tendsto (fun i => A i v) l (𝓝 v) := by
  intro v
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp hdense v (ε / 3) hε3
  have hxlim : Tendsto (fun i => A i (r x)) l (𝓝 (r x)) :=
    strong_from_diagonal_contraction
      (Eventually.of_forall (fun i => hnorm i (r x))) (hdiag x)
  filter_upwards [Metric.tendsto_nhds.mp hxlim (ε / 3) hε3] with i hi
  calc
    dist (A i v) v ≤ dist (A i v) (A i (r x)) +
        (dist (A i (r x)) (r x) + dist (r x) v) :=
      (dist_triangle _ (A i (r x)) _).trans
        (add_le_add_right (dist_triangle _ (r x) _) _)
    _ ≤ dist v (r x) + (dist (A i (r x)) (r x) + dist v (r x)) := by
      rw [dist_comm (r x) v]
      exact add_le_add_left (hlip i v (r x)) _
    _ < ε := by linarith

#print axioms strong_from_diagonal_contraction
#print axioms strong_from_dense_diagonal

end ShantiDraconis.WitnessBooks.YM
