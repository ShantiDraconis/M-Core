import Mathlib
theorem mc04_coexistence : 0 < Hyperreal.epsilon ∧ Hyperreal.stdPart Hyperreal.epsilon = 0 :=
  ⟨Hyperreal.epsilon_pos, Hyperreal.stdPart_epsilon⟩
#print axioms mc04_coexistence
