import Mathlib
namespace ATK.UniversalOperatorWitness

universe u v
def Preserves {X : Type u} (P : X → Prop) (T : X → X) : Prop :=
  ∀ x, P x → P (T x)

theorem identity {X : Type u} (P : X → Prop) : Preserves P id :=
  fun _ h => h

theorem composition {X : Type u} {P : X → Prop} {T U : X → X}
    (hT : Preserves P T) (hU : Preserves P U) : Preserves P (T ∘ U) :=
  fun x hx => hT (U x) (hU x hx)

def iterate {X : Type u} (T : X → X) : ℕ → X → X
  | 0 => id
  | n+1 => T ∘ iterate T n

theorem iteration {X : Type u} {P : X → Prop} {T : X → X}
    (h : Preserves P T) (n : ℕ) : Preserves P (iterate T n) := by
  induction n with
  | zero => exact identity P
  | succ n ih => exact composition h ih

theorem conjunction {X : Type u} {P Q : X → Prop} {T : X → X}
    (hp : Preserves P T) (hq : Preserves Q T) :
    Preserves (fun x => P x ∧ Q x) T :=
  fun x h => ⟨hp x h.1, hq x h.2⟩

theorem transport {X : Type u} {Y : Type v} (f : X → Y)
    (P : X → Prop) (Q : Y → Prop) (T : X → X) (U : Y → Y)
    (hf : ∀ x, P x ↔ Q (f x)) (hs : Function.Surjective f)
    (hc : ∀ x, f (T x) = U (f x)) (ht : Preserves P T) :
    Preserves Q U := by
  intro y hy
  obtain ⟨x, rfl⟩ := hs y
  rw [← hc x]
  exact (hf (T x)).mp (ht x ((hf x).mpr hy))

theorem refute_producer {P Q : Prop} (h : P → Q) (hn : ¬ Q) : ¬ P :=
  fun hp => hn (h hp)

theorem discharge {P Q : Prop} (p : P) (f : P → Q) : Q := f p

theorem preserve_limit {X : Type u} [TopologicalSpace X]
    (P : X → Prop) (hc : IsClosed {x | P x})
    (x : ℕ → X) (l : X) (ht : Filter.Tendsto x Filter.atTop (nhds l))
    (hp : ∀ n, P (x n)) : P l :=
  hc.mem_of_tendsto ht (Filter.Eventually.of_forall hp)

end ATK.UniversalOperatorWitness
#print axioms ATK.UniversalOperatorWitness.iteration
#print axioms ATK.UniversalOperatorWitness.transport
#print axioms ATK.UniversalOperatorWitness.preserve_limit
