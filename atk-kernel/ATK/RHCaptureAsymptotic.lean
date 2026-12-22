import ATK.RHCaptureAlgebra
import ATK.RHThresholdGain

open Filter Topology
namespace ATK.RHCaptureAsymptotic

/-- The finite certified estimate yields convergence under the explicit
    divergence hypothesis. This theorem is not a producer of divergence. -/
theorem tendsto_of_divergent_capture (d a : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n)
    (hstep : ∀ n, d (n+1) = d n * (1-a n))
    (hdiv : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, a k) atTop atTop) :
    Tendsto d atTop (𝓝 0) := by
  have hexp : Tendsto (fun n : ℕ => Real.exp (- ∑ k ∈ Finset.range n, a k)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
  have hupper : Tendsto (fun n : ℕ => d 0 * Real.exp (- ∑ k ∈ Finset.range n, a k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := d 0)).mul hexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hd
    (ATK.RHCaptureAlgebra.finite_capture_bound d a hd hstep)

/-- Relative gain recurrence for the unchanged concrete residual.
    The positivity hypothesis is retained until independently kernel-certified. -/
theorem concrete_relative_step (N : ℕ → ℕ)
    (hpos : ∀ j, 0 < ATK.Conditional.Riemann.DN (N j)) (j : ℕ) :
    ATK.Conditional.Riemann.DN (N (j+1)) =
      ATK.Conditional.Riemann.DN (N j) *
        (1 - (ATK.Conditional.Riemann.DN (N j) -
          ATK.Conditional.Riemann.DN (N (j+1))) /
          ATK.Conditional.Riemann.DN (N j)) := by
  field_simp [ne_of_gt (hpos j)] <;> ring

end ATK.RHCaptureAsymptotic

#print axioms ATK.RHCaptureAsymptotic.tendsto_of_divergent_capture
#print axioms ATK.RHCaptureAsymptotic.concrete_relative_step
