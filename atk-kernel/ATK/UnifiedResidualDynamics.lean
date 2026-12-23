import ATK.ResidualOperations

namespace Shanti.UnifiedResidualDynamics

structure Bilateral (X : Type) (P : X → Prop) where
  positive : X → Prop
  negative : X → Prop
  prove : ∀ x, positive x → P x
  refute : ∀ x, negative x → ¬ P x

def residual {X : Type} {P : X → Prop} (d : Bilateral X P) (x : X) : Prop :=
  ¬ d.positive x ∧ ¬ d.negative x

theorem exclusion {X : Type} {P : X → Prop} (d : Bilateral X P) (x : X) :
    ¬ (d.positive x ∧ d.negative x) :=
  fun h => d.refute x h.2 (d.prove x h.1)

def merge {X : Type} {P : X → Prop} (d e : Bilateral X P) : Bilateral X P where
  positive := fun x => d.positive x ∨ e.positive x
  negative := fun x => d.negative x ∨ e.negative x
  prove := fun x h => h.elim (d.prove x) (e.prove x)
  refute := fun x h => h.elim (d.refute x) (e.refute x)

theorem commonResidual {X : Type} {P : X → Prop} (d e : Bilateral X P) (x : X) :
    residual (merge d e) x ↔ residual d x ∧ residual e x :=
  ⟨fun h => ⟨⟨fun a => h.1 (Or.inl a), fun b => h.2 (Or.inl b)⟩,
               ⟨fun a => h.1 (Or.inr a), fun b => h.2 (Or.inr b)⟩⟩,
   fun h => ⟨fun a => a.elim h.1.1 h.2.1, fun b => b.elim h.1.2 h.2.2⟩⟩

theorem strengthenExclusion {X : Type} {P : X → Prop} (d : Bilateral X P)
    (x : X) (n : d.negative x) {H : Prop} (f : H → P x) : ¬ H :=
  fun h => d.refute x n (f h)

def witness {X : Type} {P : X → Prop} (d : Bilateral X P) (x : X)
    (h : PSum (d.positive x) (d.negative x)) : PSum (P x) (¬ P x) :=
  match h with
  | .inl a => .inl (d.prove x a)
  | .inr b => .inr (d.refute x b)

#print axioms exclusion
#print axioms commonResidual
#print axioms strengthenExclusion
#print axioms witness
end Shanti.UnifiedResidualDynamics
