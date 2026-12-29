import Mathlib.Data.Real.Basic

namespace ATK.TUNSBridgeRepair

universe u v w
/-- Exact configuration/observation/invariant field types from TUNS.Framework. -/
structure Framework where
  X : Type u
  L : Type v
  G : Type w
  loc : X → L
  glob : X → G

structure Morphism (F G : Framework) where
  mapX : F.X → G.X
  mapL : F.L → G.L
  mapG : F.G → G.G
  local_compat : ∀ x : F.X, mapL (F.loc x) = G.loc (mapX x)
  global_compat : ∀ x : F.X, mapG (F.glob x) = G.glob (mapX x)

class HasGap (F : Framework) where
  target : F.L
  gap : F.X → ℝ
  gap_zero_iff : ∀ x : F.X, gap x = 0 ↔ F.loc x = target

def Satisfies (F : Framework) [HasGap F] : Prop :=
  ∀ x : F.X, HasGap.gap x = 0

/-- Extension of a function constant on each fiber. The codomain
inhabitation is used solely for values outside the image. -/
theorem factors_iff_fiber {A B E : Type*} [Nonempty E] (p : A → B) (f : A → E) :
    (∃ g : B → E, ∀ x, g (p x) = f x) ↔
    ∀ x y, p x = p y → f x = f y := by
  classical
  constructor
  · rintro ⟨g,hg⟩ x y hp
    rw [← hg x, ← hg y, hp]
  · intro h
    let g : B → E := fun b =>
      if hb : ∃ x, p x = b then f (Classical.choose hb) else Classical.choice inferInstance
    refine ⟨g, ?_⟩
    intro x
    have he : ∃ y, p y = p x := ⟨x,rfl⟩
    unfold g
    rw [dif_pos he]
    exact h _ _ (Classical.choose_spec he)

/-- Exact TUNS morphism criterion for a prescribed configuration map:
its induced local and global observables must be constant on the old fibers. -/
theorem bridge_with_map_iff (F G : Framework) [Nonempty G.L] [Nonempty G.G]
    (f : F.X → G.X) :
    (∃ m : Morphism F G, m.mapX = f) ↔
    (∀ x y, F.loc x = F.loc y → G.loc (f x) = G.loc (f y)) ∧
    (∀ x y, F.glob x = F.glob y → G.glob (f x) = G.glob (f y)) := by
  constructor
  · rintro ⟨m,rfl⟩
    constructor
    · intro x y h
      rw [← m.local_compat x, ← m.local_compat y, h]
    · intro x y h
      rw [← m.global_compat x, ← m.global_compat y, h]
  · rintro ⟨hl,hg⟩
    obtain ⟨l, hl⟩ := (factors_iff_fiber F.loc (G.loc ∘ f)).mpr hl
    obtain ⟨g, hg⟩ := (factors_iff_fiber F.glob (G.glob ∘ f)).mpr hg
    exact ⟨⟨f,l,g,hl,hg⟩,rfl⟩

theorem constant_morphism (F G : Framework) (y : G.X) :
    Nonempty (Morphism F G) :=
  ⟨⟨fun _ => y, fun _ => G.loc y, fun _ => G.glob y, fun _ => rfl, fun _ => rfl⟩⟩

theorem morphism_iff_of_source_nonempty (F G : Framework) [Nonempty F.X] :
    Nonempty (Morphism F G) ↔ Nonempty G.X := by
  constructor
  · rintro ⟨m⟩
    exact ⟨m.mapX (Classical.choice inferInstance)⟩
  · rintro ⟨y⟩
    exact constant_morphism F G y

/-- Gap transfer requires the target value to be preserved and the
configuration map to cover the entire codomain. -/
theorem transfer_forward {F G : Framework} [HasGap F] [HasGap G]
    (m : Morphism F G)
    (ht : m.mapL (HasGap.target (F := F)) = HasGap.target (F := G))
    (hs : Function.Surjective m.mapX)
    (hf : Satisfies F) : Satisfies G := by
  intro y
  obtain ⟨x,rfl⟩ := hs y
  apply (HasGap.gap_zero_iff _).mpr
  rw [← m.local_compat, (HasGap.gap_zero_iff x).mp (hf x), ht]

theorem transfer_reverse {F G : Framework} [HasGap F] [HasGap G]
    (m : Morphism F G)
    (ht : m.mapL (HasGap.target (F := F)) = HasGap.target (F := G))
    (hi : Function.Injective m.mapL)
    (hg : Satisfies G) : Satisfies F := by
  intro x
  apply (HasGap.gap_zero_iff x).mpr
  apply hi
  rw [m.local_compat, ht]
  exact (HasGap.gap_zero_iff _).mp (hg _)

theorem transfer_equiv {F G : Framework} [HasGap F] [HasGap G]
    (m : Morphism F G)
    (ht : m.mapL (HasGap.target (F := F)) = HasGap.target (F := G))
    (hs : Function.Surjective m.mapX) (hi : Function.Injective m.mapL) :
    Satisfies F ↔ Satisfies G :=
  ⟨transfer_forward m ht hs, transfer_reverse m ht hi⟩

/-- Forward transfer has the weaker exact condition that the image of the
source covers every nonzero-gap configuration. This avoids requiring
surjectivity on irrelevant already-solved configurations. -/
theorem transfer_forward_cover_violators {F G : Framework} [HasGap F] [HasGap G]
    (m : Morphism F G)
    (ht : m.mapL (HasGap.target (F := F)) = HasGap.target (F := G))
    (hs : ∀ y : G.X, HasGap.gap y ≠ 0 → ∃ x, m.mapX x = y)
    (hf : Satisfies F) : Satisfies G := by
  intro y
  by_contra hy
  obtain ⟨x,rfl⟩ := hs y hy
  apply hy
  apply (HasGap.gap_zero_iff _).mpr
  rw [← m.local_compat, (HasGap.gap_zero_iff x).mp (hf x), ht]

end ATK.TUNSBridgeRepair

#print axioms ATK.TUNSBridgeRepair.factors_iff_fiber
#print axioms ATK.TUNSBridgeRepair.bridge_with_map_iff
#print axioms ATK.TUNSBridgeRepair.constant_morphism
#print axioms ATK.TUNSBridgeRepair.morphism_iff_of_source_nonempty
#print axioms ATK.TUNSBridgeRepair.transfer_forward
#print axioms ATK.TUNSBridgeRepair.transfer_reverse
#print axioms ATK.TUNSBridgeRepair.transfer_equiv
#print axioms ATK.TUNSBridgeRepair.transfer_forward_cover_violators
