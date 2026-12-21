import ATK.ResidualResolution

namespace ATK.ConflictResolution

theorem conflict_theorem {A B P : Prop}
    (positive : A → P) (negative : B → ¬ P) :
    ¬ (A ∧ B) :=
  fun h => negative h.2 (positive h.1)

theorem positive_excludes_negative_context {A B P : Prop}
    (positive : A → P) (negative : B → ¬ P) (a : A) : ¬ B :=
  fun b => negative b (positive a)

theorem negative_excludes_positive_context {A B P : Prop}
    (positive : A → P) (negative : B → ¬ P) (b : B) : ¬ A :=
  fun a => negative b (positive a)

theorem shared_context_residual {C R S P : Prop}
    (positive : C ∧ R → P) (negative : C ∧ S → ¬ P)
    (common : C) : ¬ (R ∧ S) :=
  fun h => negative ⟨common, h.2⟩ (positive ⟨common, h.1⟩)

end ATK.ConflictResolution

#print axioms ATK.ConflictResolution.conflict_theorem
#print axioms ATK.ConflictResolution.positive_excludes_negative_context
#print axioms ATK.ConflictResolution.negative_excludes_positive_context
#print axioms ATK.ConflictResolution.shared_context_residual
