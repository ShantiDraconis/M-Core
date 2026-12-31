import ATK.HodgeComponentsZero20261230
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ATK.HodgeOficial ATK.HodgeOfficialCycleLinear ATK.HodgeOfficialVanishing
open ATK.Conditional.Hodge ATK.HodgeComponentsZero20261230
namespace ATK.HodgeComponentsZeroResidual20261230

def ComponentZeroCovered (C : ConstrucoesHodge) (V : VariedadeProjetivaLisa) : Prop :=
  Finite (ZerothHomotopy (C.an V)) ∧ ComponentPointWitness C V

theorem knownCases_iff_component_zero_remaining {C : ConstrucoesHodge} (hC : Coerente C) :
    KnownCases (modelo C) ↔ ∀ (V : VariedadeProjetivaLisa) (p : ℕ)
      (a : H2p (C.an V) p), (p ≤ 1 ∨ V.n ≤ p + 1) → a ≠ 0 →
      (p = 0 ∨ ¬ TotallyDisconnectedSpace (C.an V)) →
      ¬ (p = 0 ∧ ComponentZeroCovered C V) →
      ATK.L3Base.IsHodgeClass (C.hodge V p) a →
      ∃ z ∈ CiclosCodim V.X p, C.cl V p z = a := by
  constructor
  · intro h V p a hp _ _ _ ha
    exact h V trivial p a hp ha
  · intro h V _ p a hp ha
    change H2p (C.an V) p at a
    change p ≤ 1 ∨ V.n ≤ p + 1 at hp
    change ATK.L3Base.IsHodgeClass (C.hodge V p) a at ha
    change ∃ z ∈ CiclosCodim V.X p, C.cl V p z = a
    by_cases hzero : a = 0
    · rw [hzero]
      exact zero_class_algebraic hC V p
    by_cases hz : p = 0 ∧ ComponentZeroCovered C V
    · rcases hz with ⟨rfl,hfinite,hpoints⟩
      letI : Finite (ZerothHomotopy (C.an V)) := hfinite
      letI : Fintype (ZerothHomotopy (C.an V)) := Fintype.ofFinite _
      exact degree_zero_from_component_points hC V hpoints a
    · by_cases hp0 : p = 0
      · exact h V p a hp hzero (Or.inl hp0) hz ha
      · by_cases ht : TotallyDisconnectedSpace (C.an V)
        · letI := ht
          exact positive_codim_algebraic_of_totallyDisconnected hC V p (Nat.pos_of_ne_zero hp0) a
        · exact h V p a hp hzero (Or.inr ht) hz ha
#print axioms knownCases_iff_component_zero_remaining
end ATK.HodgeComponentsZeroResidual20261230
