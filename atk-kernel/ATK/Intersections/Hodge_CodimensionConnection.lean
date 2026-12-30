import ATK.Conditional.Hodge
namespace ATK.Intersections.HodgeCodimensionConnection
open ATK.Conditional.Hodge
universe u v
theorem hodge_iff_branches (M : HodgeModel.{u,v}) :
    HodgeConjectureQ M ↔ KnownCases M ∧ MiddleCodimensionQ M := by
  constructor
  · intro h
    have hc := (hodgeClassical_iff M).mp h
    exact ⟨fun X hX p a _ ha => hc X hX p a ha,
      (middleClassical_iff M).mpr (fun X hX p a _ _ ha => hc X hX p a ha)⟩
  · rintro ⟨hB, hO⟩
    exact hodge_conditional hB hO
end ATK.Intersections.HodgeCodimensionConnection
#print axioms ATK.Intersections.HodgeCodimensionConnection.hodge_iff_branches
