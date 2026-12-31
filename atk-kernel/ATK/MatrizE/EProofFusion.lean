import ATK.MatrizE.ETransport
import ATK.Pares313_20261231
/-! # Matriz E · fusão e compressão de componentes

`compressao_componente`: uma componente de equivalência (família não vazia de enunciados todos equivalentes a
`Q`) comprime a `Q`: provar a família é provar `Q`, e nada mais.
-/
namespace ATK.MatrizE

theorem compressao_componente {ι : Type*} [Nonempty ι] (P : ι → Prop) (Q : Prop) (h : ∀ i, P i ↔ Q) :
    (∀ i, P i) ↔ Q :=
  ⟨fun hp => (h (Classical.arbitrary ι)).1 (hp _), fun hq i => (h i).2 hq⟩

#print axioms compressao_componente
end ATK.MatrizE
