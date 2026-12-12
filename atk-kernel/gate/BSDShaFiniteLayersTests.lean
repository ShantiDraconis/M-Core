import ATK.BSDShaFiniteLayers

example (E : WeierstrassCurve ℚ) (B : ℕ)
    (ht : ∀ a : ATK.BSDRefinada.sha E, ∃ m : ℕ, 0 < m ∧ m • a = 0)
    (hf : ∀ m : ℕ, 0 < m → Finite {a : ATK.BSDRefinada.sha E // m • a = 0})
    (hb : ∀ m : ℕ, 0 < m → Nat.card {a : ATK.BSDRefinada.sha E // m • a = 0} ≤ B) :
    Nat.card (ATK.BSDRefinada.sha E) ≤ B :=
  (ATK.BSDShaFiniteLayers.sha_finite_of_bounded_layers E B ht hf hb).2
