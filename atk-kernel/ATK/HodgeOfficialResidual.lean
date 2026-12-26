import ATK.HodgeOfficialVanishing

open ATK.HodgeOficial ATK.HodgeOfficialCycleLinear ATK.HodgeOfficialVanishing
open ATK.Conditional.Hodge

namespace ATK.HodgeOfficialResidual

/-- The zero class and the positive-degree totally disconnected cases now
have actual cycle witnesses; the residual retains degree zero. -/
theorem hodgeOficial_iff_nonzero_remaining {C : ConstrucoesHodge}
    (hC : Coerente C) :
    HodgeOficial C ↔ ∀ (V : VariedadeProjetivaLisa) (p : ℕ)
      (α : H2p (C.an V) p), α ≠ 0 →
      (p = 0 ∨ ¬ TotallyDisconnectedSpace (C.an V)) →
      ATK.L3Base.IsHodgeClass (C.hodge V p) α →
      ∃ z ∈ CiclosCodim V.X p, C.cl V p z = α := by
  constructor
  · intro h V p α _ _ hα
    exact h V p α hα
  · intro h V p α hα
    by_cases hz : α = (0 : H2p (C.an V) p)
    · rw [hz]
      exact zero_class_algebraic hC V p
    by_cases hp : p = 0
    · exact h V p α hz (Or.inl hp) hα
    by_cases ht : TotallyDisconnectedSpace (C.an V)
    · letI := ht
      exact positive_codim_algebraic_of_totallyDisconnected hC V p (by omega) α
    · exact h V p α hz (Or.inr ht) hα

/-- Exact B5 on the official model, after removing the proved slices only. -/
theorem knownCases_iff_nonzero_remaining {C : ConstrucoesHodge}
    (hC : Coerente C) :
    KnownCases (modelo C) ↔ ∀ (V : VariedadeProjetivaLisa) (p : ℕ)
      (α : H2p (C.an V) p), (p ≤ 1 ∨ V.n ≤ p + 1) → α ≠ 0 →
      (p = 0 ∨ ¬ TotallyDisconnectedSpace (C.an V)) →
      ATK.L3Base.IsHodgeClass (C.hodge V p) α →
      ∃ z ∈ CiclosCodim V.X p, C.cl V p z = α := by
  constructor
  · intro h V p α hp _ _ hα
    exact h V trivial p α hp hα
  · intro h V _ p α hp hα
    change ∃ z ∈ CiclosCodim V.X p, C.cl V p z = α
    by_cases hz : α = (0 : H2p (C.an V) p)
    · rw [hz]
      exact zero_class_algebraic hC V p
    by_cases hp0 : p = 0
    · exact h V p α hp hz (Or.inl hp0) hα
    by_cases ht : TotallyDisconnectedSpace (C.an V)
    · letI := ht
      exact positive_codim_algebraic_of_totallyDisconnected hC V p (by omega) α
    · exact h V p α hp hz (Or.inr ht) hα

/-- Exact middle-codimension residual: p≥2 already excludes p=0. -/
theorem middleCodimension_iff_nonzero_remaining {C : ConstrucoesHodge}
    (hC : Coerente C) :
    MiddleCodimension (modelo C) ↔ ∀ (V : VariedadeProjetivaLisa) (p : ℕ)
      (α : H2p (C.an V) p), 2 ≤ p → p + 2 ≤ V.n → α ≠ 0 →
      ¬ TotallyDisconnectedSpace (C.an V) →
      ATK.L3Base.IsHodgeClass (C.hodge V p) α →
      ∃ z ∈ CiclosCodim V.X p, C.cl V p z = α := by
  constructor
  · intro h V p α hp hn _ _ hα
    exact h V trivial p α hp hn hα
  · intro h V _ p α hp hn hα
    change ∃ z ∈ CiclosCodim V.X p, C.cl V p z = α
    by_cases hz : α = (0 : H2p (C.an V) p)
    · rw [hz]
      exact zero_class_algebraic hC V p
    by_cases ht : TotallyDisconnectedSpace (C.an V)
    · letI := ht
      exact positive_codim_algebraic_of_totallyDisconnected hC V p (by omega) α
    · exact h V p α hp hn hz ht hα

end ATK.HodgeOfficialResidual

#print axioms ATK.HodgeOfficialResidual.hodgeOficial_iff_nonzero_remaining
#print axioms ATK.HodgeOfficialResidual.knownCases_iff_nonzero_remaining
#print axioms ATK.HodgeOfficialResidual.middleCodimension_iff_nonzero_remaining
