import ATK.MatrizE.EUniversal
/-! # Matriz E · transporte por caminhos

* `transporte_caminho`: uma cadeia de implicações de comprimento arbitrário transporta o primeiro elo ao último.
* `transporte_bipolar`: uma cadeia de equivalências transporta nos dois sentidos.
-/
namespace ATK.MatrizE

/-- Cada passo consecutivo da lista é uma implicação. -/
def CadeiaImp : List Prop → Prop
  | a :: b :: t => (a → b) ∧ CadeiaImp (b :: t)
  | _ => True

/-- Cada passo consecutivo é uma equivalência. -/
def CadeiaIff : List Prop → Prop
  | a :: b :: t => (a ↔ b) ∧ CadeiaIff (b :: t)
  | _ => True

theorem transporte_caminho : ∀ (l : List Prop) (A : Prop), CadeiaImp (A :: l) → A →
    (A :: l).getLast (List.cons_ne_nil _ _)
  | [], _, _, h => h
  | B :: t, _, ⟨hab, hc⟩, h => by
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact transporte_caminho t B hc (hab h)

theorem cadeiaImp_rev : ∀ (l : List Prop) (A : Prop), CadeiaIff (A :: l) →
    CadeiaImp (A :: l) ∧ ((A :: l).getLast (List.cons_ne_nil _ _) → A)
  | [], _, _ => ⟨trivial, id⟩
  | B :: t, _, ⟨hab, hc⟩ => by
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    obtain ⟨h1, h2⟩ := cadeiaImp_rev t B hc
    exact ⟨⟨hab.1, h1⟩, fun h => hab.2 (h2 h)⟩

theorem transporte_bipolar (l : List Prop) (A : Prop) (h : CadeiaIff (A :: l)) :
    A ↔ (A :: l).getLast (List.cons_ne_nil _ _) :=
  ⟨transporte_caminho l A (cadeiaImp_rev l A h).1, (cadeiaImp_rev l A h).2⟩

#print axioms transporte_caminho
#print axioms transporte_bipolar
end ATK.MatrizE
