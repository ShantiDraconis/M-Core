import ATK.LURNI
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
    MiddleCodimensionQ (modelo C) ↔ ∀ (V : VariedadeProjetivaLisa) (p : ℕ)
      (α : H2p (C.an V) p), 2 ≤ p → p + 2 ≤ V.n → α ≠ 0 →
      ¬ TotallyDisconnectedSpace (C.an V) →
      ATK.L3Base.IsHodgeClass (C.hodge V p) α →
      ∃ z ∈ CiclosCodim V.X p, C.cl V p z = α := by
  rw [middleClassical_iff]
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

namespace ATK.HodgeOfficialResidual

/-- B5 directly asks for a zero quotient class in the *original* singular
cohomology for the remaining degrees. The algebraic generators are actual
scheme points of the correct codimension. -/
theorem knownCases_iff_pointResidual_zero {C : ConstrucoesHodge} (hC : Coerente C) :
    KnownCases (modelo C) ↔ ∀ (V : VariedadeProjetivaLisa) (p : ℕ)
      (a : H2p (C.an V) p), (p ≤ 1 ∨ V.n ≤ p + 1) →
      ATK.L3Base.IsHodgeClass (C.hodge V p) a →
      (Submodule.Quotient.mk a : PointResidual C V p) = 0 := by
  constructor
  · intro h V p a hp ha
    exact (pointResidual_eq_zero_iff hC V p a).mpr (h V trivial p a hp ha)
  · intro h V _ p a hp ha
    exact (pointResidual_eq_zero_iff hC V p a).mp (h V p a hp ha)

/-- O5 is the very same residual, with the precise middle codimension
quantifiers of the original consumer; no new fidelity parameter is added. -/
theorem middleCodimension_iff_pointResidual_zero {C : ConstrucoesHodge} (hC : Coerente C) :
    MiddleCodimensionQ (modelo C) ↔ ∀ (V : VariedadeProjetivaLisa) (p : ℕ)
      (a : H2p (C.an V) p), 2 ≤ p → p+2 ≤ V.n →
      ATK.L3Base.IsHodgeClass (C.hodge V p) a →
      (Submodule.Quotient.mk a : PointResidual C V p) = 0 := by
  rw [middleClassical_iff]
  constructor
  · intro h V p a hp hn ha
    exact (pointResidual_eq_zero_iff hC V p a).mpr (h V trivial p a hp hn ha)
  · intro h V _ p a hp hn ha
    exact (pointResidual_eq_zero_iff hC V p a).mp (h V p a hp hn ha)

/-- Any nonzero residual gives an explicit obstruction in the original model,
not just a failure of a chosen finite set of generators. -/
theorem pointResidual_nonzero_iff_not_algebraic
    {C : ConstrucoesHodge} (hC : Coerente C) (V : VariedadeProjetivaLisa)
    (p : ℕ) (a : H2p (C.an V) p) :
    (Submodule.Quotient.mk a : PointResidual C V p) ≠ 0 ↔
      ¬ (modelo C).IsAlgebraic (X := V) (p := p) a :=
  not_congr (pointResidual_eq_zero_iff hC V p a)

end ATK.HodgeOfficialResidual

#print axioms ATK.HodgeOfficialResidual.knownCases_iff_pointResidual_zero
#print axioms ATK.HodgeOfficialResidual.middleCodimension_iff_pointResidual_zero
#print axioms ATK.HodgeOfficialResidual.pointResidual_nonzero_iff_not_algebraic

namespace ATK.HodgeOfficialResidual
open ATK.LURNI

/-- Any rational vector space admits a faithful family of coordinates.
No Euclidean norm, metric or finite-dimensional hypothesis is inserted. -/
noncomputable def rationalCoordinate {V : Type*} [AddCommGroup V] [Module ℚ V]
    (x : V) (i : Module.Basis.ofVectorSpaceIndex ℚ V) : ℚ :=
  (Module.Basis.ofVectorSpace ℚ V).repr x i

theorem rational_coordinate_balance_zero_iff
    {V : Type*} [AddCommGroup V] [Module ℚ V] (x : V) :
    (∀ i : Module.Basis.ofVectorSpaceIndex ℚ V,
        realBalance (rationalCoordinate x i : ℝ) 1 = 0) ↔ x = 0 := by
  constructor
  · intro h
    apply (Module.Basis.ofVectorSpace ℚ V).repr.injective
    apply Finsupp.ext
    intro i
    have hh := h i
    unfold realBalance at hh
    have hn : (rationalCoordinate x i : ℝ)^2+1^2≠0 := by positivity
    rw [div_eq_zero_iff,or_iff_left hn,mul_eq_zero] at hh
    simp only [one_ne_zero,or_false] at hh
    have hzero : (rationalCoordinate x i : ℝ)=0 := by
      rcases mul_eq_zero.mp hh with h2|h2
      · norm_num at h2
      · exact h2
    have hz : rationalCoordinate x i=0 := Rat.cast_eq_zero.mp hzero
    simpa [rationalCoordinate] using hz
  · rintro rfl i
    simp [rationalCoordinate,realBalance]

/-- The actual algebraic quotient class, not a replacement geometry.
All rational coordinates vanish iff the original class is represented
by an algebraic cycle. -/
theorem pointResidual_coordinate_balance_iff {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) (a : H2p (C.an V) p) :
    (∀ i : Module.Basis.ofVectorSpaceIndex ℚ (PointResidual C V p),
        realBalance (rationalCoordinate (Submodule.Quotient.mk a : PointResidual C V p) i : ℝ) 1 = 0) ↔
    ∃ z ∈ CiclosCodim V.X p, C.cl V p z = a :=
  (rational_coordinate_balance_zero_iff _).trans (pointResidual_eq_zero_iff hC V p a)

theorem pointResidual_nonzero_coordinate_iff {C : ConstrucoesHodge} (hC : Coerente C)
    (V : VariedadeProjetivaLisa) (p : ℕ) (a : H2p (C.an V) p) :
    (∃ i : Module.Basis.ofVectorSpaceIndex ℚ (PointResidual C V p),
        realBalance (rationalCoordinate (Submodule.Quotient.mk a : PointResidual C V p) i : ℝ) 1 ≠ 0) ↔
    ¬ (modelo C).IsAlgebraic (X:=V) (p:=p) a := by
  rw [← pointResidual_nonzero_iff_not_algebraic hC V p a]
  have hh := not_congr (rational_coordinate_balance_zero_iff (Submodule.Quotient.mk a : PointResidual C V p))
  push_neg at hh
  exact hh

theorem knownCases_iff_oriented_coordinates {C : ConstrucoesHodge} (hC : Coerente C) :
    KnownCases (modelo C) ↔ ∀ (V : VariedadeProjetivaLisa) (p : ℕ)
      (a : H2p (C.an V) p), (p ≤ 1 ∨ V.n ≤ p+1) →
      ATK.L3Base.IsHodgeClass (C.hodge V p) a →
      ∀ i : Module.Basis.ofVectorSpaceIndex ℚ (PointResidual C V p),
        realBalance (rationalCoordinate (Submodule.Quotient.mk a : PointResidual C V p) i : ℝ) 1 = 0 := by
  rw [knownCases_iff_pointResidual_zero hC]
  constructor
  · intro h V p a hp ha
    exact (rational_coordinate_balance_zero_iff _).mpr (h V p a hp ha)
  · intro h V p a hp ha
    exact (rational_coordinate_balance_zero_iff _).mp (h V p a hp ha)

theorem middleCodimension_iff_oriented_coordinates {C : ConstrucoesHodge} (hC : Coerente C) :
    MiddleCodimensionQ (modelo C) ↔ ∀ (V : VariedadeProjetivaLisa) (p : ℕ)
      (a : H2p (C.an V) p), 2 ≤ p → p+2 ≤ V.n →
      ATK.L3Base.IsHodgeClass (C.hodge V p) a →
      ∀ i : Module.Basis.ofVectorSpaceIndex ℚ (PointResidual C V p),
        realBalance (rationalCoordinate (Submodule.Quotient.mk a : PointResidual C V p) i : ℝ) 1 = 0 := by
  rw [middleCodimension_iff_pointResidual_zero hC]
  constructor
  · intro h V p a hp hn ha
    exact (rational_coordinate_balance_zero_iff _).mpr (h V p a hp hn ha)
  · intro h V p a hp hn ha
    exact (rational_coordinate_balance_zero_iff _).mp (h V p a hp hn ha)

#print axioms rational_coordinate_balance_zero_iff
#print axioms pointResidual_coordinate_balance_iff
#print axioms pointResidual_nonzero_coordinate_iff
#print axioms knownCases_iff_oriented_coordinates
#print axioms middleCodimension_iff_oriented_coordinates
end ATK.HodgeOfficialResidual
