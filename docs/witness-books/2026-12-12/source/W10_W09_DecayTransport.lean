import W10_Uniformity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

open Filter Topology
open scoped InnerProductSpace

namespace ShantiDraconis.WitnessBooks.YM

/-- The diagonal estimate on the already reconstructed symmetric semigroup
controls its action on the centered Hilbert space, with the same rate. -/
theorem norm_decay_from_diagonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : ℝ → E → E) (m : ℝ)
    (hsem : ∀ t, 0 ≤ t → ∀ v, P (t+t) v = P t (P t v))
    (hsymm : ∀ t, 0 ≤ t → ∀ u v, ⟪u, P t v⟫_ℂ = ⟪P t u, v⟫_ℂ)
    (hdiag : ∀ t, 0 ≤ t → ∀ v,
      (⟪v, P t v⟫_ℂ).re ≤ ‖v‖ ^ 2 * Real.exp (-(m*t))) :
    ∀ t, 0 ≤ t → ∀ v, ‖P t v‖ ≤ ‖v‖ * Real.exp (-(m*t)) := by
  intro t ht v
  have hinner : ⟪v, P (t+t) v⟫_ℂ = ⟪P t v, P t v⟫_ℂ := by
    rw [hsem t ht v, hsymm t ht v (P t v)]
  have h := hdiag (t+t) (add_nonneg ht ht) v
  rw [hinner] at h
  change RCLike.re ⟪P t v, P t v⟫_ℂ ≤ _ at h
  rw [inner_self_eq_norm_sq (𝕜 := ℂ)] at h
  have hexp : Real.exp (-(m*(t+t))) = (Real.exp (-(m*t)))^2 := by
    rw [show -(m*(t+t)) = -(m*t) + -(m*t) by ring, Real.exp_add, pow_two]
  rw [hexp, ← mul_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mp h

/-- Uses W10's actual scalar limit theorem to supply the input of the
W09 norm estimate. The centered space, symmetric semigroup, correlation
limits, and one cutoff-uniform rate are still hypotheses. -/
theorem norm_decay_from_cutoff_limits
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : ℝ → E → E) (m : ℝ)
    (hsem : ∀ t, 0 ≤ t → ∀ v, P (t+t) v = P t (P t v))
    (hsymm : ∀ t, 0 ≤ t → ∀ u v, ⟪u, P t v⟫_ℂ = ⟪P t u, v⟫_ℂ)
    (corr variance physTime : ℝ → E → ℕ → ℝ)
    (hc : ∀ t, 0 ≤ t → ∀ v,
      Tendsto (corr t v) atTop (𝓝 (⟪v, P t v⟫_ℂ).re))
    (hv : ∀ t, 0 ≤ t → ∀ v, Tendsto (variance t v) atTop (𝓝 (‖v‖^2)))
    (htime : ∀ t, 0 ≤ t → ∀ v, Tendsto (physTime t v) atTop (𝓝 t))
    (hcut : ∀ t, 0 ≤ t → ∀ v, ∀ᶠ n in atTop,
      |corr t v n| ≤ variance t v n * Real.exp (-(m*physTime t v n))) :
    ∀ t, 0 ≤ t → ∀ v, ‖P t v‖ ≤ ‖v‖ * Real.exp (-(m*t)) := by
  apply norm_decay_from_diagonal P m hsem hsymm
  intro t ht v
  exact (le_abs_self _).trans (uniform_clustering_survives_correlator_limit
    (hc t ht v) (hv t ht v) (htime t ht v) (hcut t ht v))

#print axioms norm_decay_from_diagonal
#print axioms norm_decay_from_cutoff_limits
end ShantiDraconis.WitnessBooks.YM
