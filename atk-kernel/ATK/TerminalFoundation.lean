import ATK.TerminalWitnesses
import ATK.CompressionFoundation

namespace ATK.TerminalFoundation
universe u v

theorem inhabitant_exists {T : Sort u} (p : T) : Nonempty T := ⟨p⟩

theorem inhabitant_transfer {A : Sort u} {B : Sort v}
    (f : A → B) (p : A) : Nonempty B := ⟨f p⟩

theorem inhabitant_composition {A : Type u} {B : Type v}
    (a : Nonempty A) (b : Nonempty B) : Nonempty (A × B) := by
  obtain ⟨x⟩ := a
  obtain ⟨y⟩ := b
  exact ⟨(x, y)⟩

theorem inhabitant_refutation {T : Sort u} (r : T → False) :
    ¬ Nonempty T := by
  intro h
  obtain ⟨p⟩ := h
  exact r p

theorem bilateral_exclusion {P : Prop} (p : P) (r : ¬ P) : False := r p

theorem proposition_witness {P : Prop} : Nonempty P ↔ P := by
  constructor
  · rintro ⟨p⟩
    exact p
  · exact fun p => ⟨p⟩

end ATK.TerminalFoundation

#print axioms ATK.TerminalFoundation.inhabitant_exists
#print axioms ATK.TerminalFoundation.inhabitant_transfer
#print axioms ATK.TerminalFoundation.inhabitant_composition
#print axioms ATK.TerminalFoundation.inhabitant_refutation
#print axioms ATK.TerminalFoundation.bilateral_exclusion
#print axioms ATK.TerminalFoundation.proposition_witness
