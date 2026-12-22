namespace RH.NB

/-- Abstract interface for the quantitative NB experiment.  Concrete analytic
    definitions are intentionally deferred until the Hilbert space is fixed. -/
structure QuantitativeNBBridge (M H : Type) where
  regularize : ℝ → M → M
  transfer : M → H
  energy : M → ℝ
  distance : ℕ → H → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ → ℝ
  estimate : ∀ (N : ℕ) (ε : ℝ) (m : M),
    distance N (transfer (regularize ε m)) ≤ A N * energy m + B N ε

/-- The remaining asymptotic content is deliberately represented as data to
    be proved, rather than hidden as an axiom or `sorry`. -/
structure NBDecayObligations (b : QuantitativeNBBridge M H) where
  A_tends_to_zero : Prop
  B_tends_to_zero : Prop
  distance_to_criterion : Prop

end RH.NB
