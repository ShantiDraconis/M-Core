import ATK.MatrizE.EWitnessConstruction
/-! # Matriz E · fechamento terminal

`fechamento_exige_todas`: o fechamento terminal da lista de folhas exige estado terminal em cada uma; com
`nenhuma_terminal`, hoje nenhuma lista não vazia de folhas está fechada.
-/
namespace ATK.MatrizE
def Fechada (l : List Folha) : Prop := ∀ f ∈ l, estado f = .terminal
theorem nada_fechado (l : List Folha) (hl : l ≠ []) : ¬ Fechada l := by
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil l hl
  exact fun h => nenhuma_terminal f (h f hf)
#print axioms nada_fechado
end ATK.MatrizE
