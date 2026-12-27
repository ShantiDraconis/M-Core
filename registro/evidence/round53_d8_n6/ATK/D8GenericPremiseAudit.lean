import ATK.D8ExactReplay
open SimpleGraph
namespace ATK.D8ExactReplay

theorem disconnected_example : ¬ (⊥ : SimpleGraph (Fin 2)).Connected :=
  SimpleGraph.not_connected_bot

theorem negative_weight_example : ¬ ∀ x y : V, 0 ≤ (fun _ _ : V => (-1 : ℝ)) x y := by
  intro h
  have h1 := h 0 0
  norm_num at h1

theorem zero_weight_edge_example :
    ¬ ∀ x y : V, cube.Adj x y → (1 : ℝ) ≤ (fun _ _ : V => (0 : ℝ)) x y := by
  intro h
  have ha : cube.Adj 0 1 := by
    decide
  have h1 := h 0 1 ha
  norm_num at h1

#print axioms disconnected_example
#print axioms negative_weight_example
#print axioms zero_weight_edge_example
end ATK.D8ExactReplay
