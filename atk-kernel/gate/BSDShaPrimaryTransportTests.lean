import ATK.BSDShaPrimaryTransport

example (E : WeierstrassCurve ℚ)
    (torsion : ∀ a : ATK.BSDRefinada.sha E, ∃ m : ℕ, 0 < m ∧ m • a = 0)
    (finiteLayer : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      Finite {a : ATK.BSDRefinada.sha E // p ^ k • a = 0})
    (boundOne : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      Nat.card {a : ATK.BSDRefinada.sha E // p ^ k • a = 0} ≤ 1) :
    Finite (ATK.BSDRefinada.sha E) :=
  ATK.BSDShaPrimaryTransport.sha_finite_of_factorization_bound E 1 torsion finiteLayer
    (by intro p hp k; simpa using boundOne p hp k)
