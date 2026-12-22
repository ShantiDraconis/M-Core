import Mathlib
open Hyperreal ArchimedeanClass
theorem mc04_coexistence : 0 < Hyperreal.epsilon ∧ stdPart Hyperreal.epsilon = 0 :=
  ⟨Hyperreal.epsilon_pos, stdPart_of_mk_ne_zero archimedeanClassMk_epsilon_pos.ne'⟩
#print axioms mc04_coexistence
