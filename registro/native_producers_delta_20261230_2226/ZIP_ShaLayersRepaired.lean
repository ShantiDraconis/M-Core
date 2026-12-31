import Mathlib
namespace ATK.BSDDelta
 theorem layer_injective {A B : Type*} (f : A → B) (hf : Function.Injective f) [Fintype A] [Fintype B] : Fintype.card A ≤ Fintype.card B :=
  Fintype.card_le_of_injective f hf
 theorem bounded_layers_stabilize (h : ℕ → ℕ) (hm : Antitone h) : ∃ K, ∀ k ≥ K, h k = h K := by
  classical
  let S : Set ℕ := Set.range h
  have hs : ∃ x, x ∈ S := ⟨h 0, ⟨0, rfl⟩⟩
  obtain ⟨K, hK⟩ := Nat.find_spec hs
  refine ⟨K, ?_⟩
  intro k hk
  apply le_antisymm (hm hk)
  rw [hK]
  exact Nat.find_min' hs ⟨k, rfl⟩
end ATK.BSDDelta
