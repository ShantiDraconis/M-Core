import ATK.MathlibBridge.HodgeChartTransition

namespace ATK.MathlibBridge.HodgeGluing

/-- A map is continuous if its restrictions to an open cover are continuous.
The cover and its topology are explicit; this does not construct analytification. -/
theorem continuous_of_chart_cover {X Y I : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (U : I → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x : X, ∃ i, x ∈ U i)
    (f : X → Y) (hf : ∀ i, Continuous (fun x : ↥(U i) => f x.val)) :
    Continuous f := by
  rw [continuous_def]
  intro s hs
  have he : f ⁻¹' s = ⋃ i, U i ∩ f ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx => let ⟨i, hi⟩ := hc x; ⟨i, hi, hx⟩,
      fun ⟨_, _, hx⟩ => hx⟩
  rw [he]
  apply isOpen_iUnion
  intro i
  have h := (hf i).isOpen_preimage s hs
  have h' := (ho i).isOpenEmbedding_subtypeVal.isOpenMap _ h
  have he' : Subtype.val '' ((fun x : ↥(U i) => f x.val) ⁻¹' s) =
      U i ∩ f ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, hy, rfl⟩
  rw [← he']
  exact h'

end ATK.MathlibBridge.HodgeGluing

#print axioms ATK.MathlibBridge.HodgeGluing.continuous_of_chart_cover
