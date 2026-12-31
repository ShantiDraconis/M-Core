universe u v
namespace SGD
structure Transport (P Q : Prop) where
  forward : P → Q
  backward : Q → P

def Transport.compose {P Q R : Prop} (a : Transport P Q) (b : Transport Q R) : Transport P R :=
  ⟨fun p => b.forward (a.forward p), fun r => a.backward (b.backward r)⟩

inductive Outcome (P : Prop) (Residual : Type u) where
  | proven : P → Outcome P Residual
  | refuted : (¬ P) → Outcome P Residual
  | pending : Residual → Outcome P Residual

theorem eliminate {P Q R : Prop} (h : P → Q) (k : P → Q → R) : P → R :=
  fun p => k p (h p)

theorem partition {D : Type u} {P A : D → Prop}
    (left : ∀ x, A x → P x) (right : ∀ x, ¬ A x → P x) : ∀ x, P x := by
  classical
  intro x
  by_cases h : A x
  · exact left x h
  · exact right x h

structure IntegralObject (V : Type u) (Metadata : Type v) where
  value : V
  metadata : Metadata

def IntegralObject.map {V W : Type u} {M : Type v} (f : V → W)
    (x : IntegralObject V M) : IntegralObject W M := ⟨f x.value, x.metadata⟩

theorem map_preserves_metadata {V W : Type u} {M : Type v} (f : V → W)
    (x : IntegralObject V M) : (x.map f).metadata = x.metadata := rfl
end SGD
