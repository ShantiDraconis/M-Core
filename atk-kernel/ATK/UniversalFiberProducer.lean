import Mathlib
namespace ATK.UniversalFiberProducer
universe u v w
variable {X : Type u} {L : Type v} {G : Type w}

def Compatible (f : X → L) (g : X → G) : Prop :=
  ∀ x y, f x = f y → g x = g y

def Bridge (f : X → L) (g : X → G) : Prop :=
  ∃ T : L → G, ∀ x, T (f x) = g x

theorem bridge_compatible {f : X → L} {g : X → G}
    (h : Bridge f g) : Compatible f g := by
  obtain ⟨T,hT⟩ := h
  intro x y e
  rw [← hT x, ← hT y, e]

theorem compatible_bridge [Nonempty G] {f : X → L} {g : X → G}
    (h : Compatible f g) : Bridge f g := by
  classical
  let T : L → G := fun l =>
    if p : ∃ x, f x = l then g (Classical.choose p)
    else Classical.choice (inferInstance : Nonempty G)
  refine ⟨T, ?_⟩
  intro x
  have p : ∃ y, f y = f x := ⟨x,rfl⟩
  dsimp only [T]
  rw [dif_pos p]
  exact h _ x (Classical.choose_spec p)

theorem bridge_iff [Nonempty G] (f : X → L) (g : X → G) :
    Bridge f g ↔ Compatible f g :=
  ⟨bridge_compatible, compatible_bridge⟩

theorem collision_refutes {f : X → L} {g : X → G}
    (x y : X) (e : f x = f y) (n : g x ≠ g y) :
    ¬ Bridge f g :=
  fun h => n (bridge_compatible h x y e)

theorem compose_bridge {M : Type*} {f : X → L} {g : X → G}
    {k : X → M} (h₁ : Bridge f g) (h₂ : Bridge g k) :
    Bridge f k := by
  obtain ⟨T,hT⟩ := h₁
  obtain ⟨S,hS⟩ := h₂
  exact ⟨S ∘ T, fun x => by rw [Function.comp_apply,hT,hS]⟩

theorem bridge_unique_of_surjective {f : X → L} {g : X → G}
    (hf : Function.Surjective f) (T S : L → G)
    (hT : ∀ x, T (f x) = g x) (hS : ∀ x, S (f x) = g x) :
    T = S := by
  funext l
  obtain ⟨x,rfl⟩ := hf l
  rw [hT,hS]

end ATK.UniversalFiberProducer
#print axioms ATK.UniversalFiberProducer.bridge_iff
#print axioms ATK.UniversalFiberProducer.collision_refutes
#print axioms ATK.UniversalFiberProducer.compose_bridge
#print axioms ATK.UniversalFiberProducer.bridge_unique_of_surjective
