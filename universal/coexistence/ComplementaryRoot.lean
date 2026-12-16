import ConvergentRoot
namespace ShantiCoexistence.Complementary

def Complement {A : Type} (P : A → Prop) : A → Prop := fun x => ¬ P x

theorem complement_involution {A : Type} (P : A → Prop) (x : A) :
    Complement (Complement P) x ↔ P x := by
  classical
  exact ⟨fun h => Classical.byContradiction h, fun h hn => hn h⟩

theorem complement_union {A : Type} (P Q : A → Prop) (x : A) :
    (¬ (P x ∨ Q x)) ↔ (¬ P x ∧ ¬ Q x) :=
  ⟨fun h => ⟨fun p => h (.inl p), fun q => h (.inr q)⟩,
   fun h v => v.elim h.1 h.2⟩

theorem complement_intersection {A : Type} (P Q : A → Prop) (x : A) :
    (¬ (P x ∧ Q x)) ↔ (¬ P x ∨ ¬ Q x) := by
  classical
  constructor
  · intro h
    by_cases hp : P x
    · exact Or.inr (fun hq => h ⟨hp,hq⟩)
    · exact Or.inl hp
  · intro h hp
    exact h.elim (fun n => n hp.1) (fun n => n hp.2)

def EventuallyIn {A : Type} (S : Nat → A → Prop) (x : A) : Prop :=
  ∃ N : Nat, ∀ n ≥ N, S n x
def FrequentlyIn {A : Type} (S : Nat → A → Prop) (x : A) : Prop :=
  ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ S n x

theorem complement_liminf {A : Type} (S : Nat → A → Prop) (x : A) :
    ¬ EventuallyIn S x ↔ FrequentlyIn (fun n => Complement (S n)) x := by
  classical
  constructor
  · intro h N
    exact Classical.byContradiction (fun hn => h ⟨N, fun n hN =>
      Classical.byContradiction (fun hs => hn ⟨n,hN,hs⟩)⟩)
  · intro h ⟨N,hN⟩
    obtain ⟨n,hn,hs⟩ := h N
    exact hs (hN n hn)

theorem complement_limsup {A : Type} (S : Nat → A → Prop) (x : A) :
    ¬ FrequentlyIn S x ↔ EventuallyIn (fun n => Complement (S n)) x := by
  classical
  constructor
  · intro h
    exact Classical.byContradiction (fun hn => h (fun N =>
      Classical.byContradiction (fun hN => hn ⟨N, fun n hn' hs => hN ⟨n,hn',hs⟩⟩)))
  · intro h hf
    obtain ⟨N,hN⟩ := h
    obtain ⟨n,hn,hs⟩ := hf N
    exact hN n hn hs

structure Bridge {A B : Type} (P : A → Prop) (Q : B → Prop) where
  map : A → B
  exactness : ∀ a, P a ↔ Q (map a)

def compose {A B C : Type} {P : A → Prop} {Q : B → Prop} {R : C → Prop}
    (f : Bridge P Q) (g : Bridge Q R) : Bridge P R :=
  ⟨fun a => g.map (f.map a), fun a => (f.exactness a).trans (g.exactness (f.map a))⟩

theorem transport_complement {A B : Type} {P : A → Prop} {Q : B → Prop}
    (f : Bridge P Q) (a : A) : ¬ P a ↔ ¬ Q (f.map a) :=
  ⟨fun h q => h ((f.exactness a).mpr q), fun h p => h ((f.exactness a).mp p)⟩

theorem triple_exact {A B C : Type} {P : A → Prop} {Q : B → Prop} {R : C → Prop}
    (f : Bridge P Q) (g : Bridge Q R) (a : A) :
    P a ↔ R (g.map (f.map a)) := (compose f g).exactness a

theorem triple_complement {A B C : Type} {P : A → Prop} {Q : B → Prop} {R : C → Prop}
    (f : Bridge P Q) (g : Bridge Q R) (a : A) :
    ¬ P a ↔ ¬ R (g.map (f.map a)) := transport_complement (compose f g) a

theorem universal_pullback {A B : Type} {P : A → Prop} {Q : B → Prop}
    (f : Bridge P Q) (h : ∀ b, Q b) : ∀ a, P a :=
  fun a => (f.exactness a).mpr (h (f.map a))

theorem universal_pushforward {A B : Type} {P : A → Prop} {Q : B → Prop}
    (f : Bridge P Q) (cover : ∀ b, ∃ a, f.map a = b)
    (h : ∀ a, P a) : ∀ b, Q b := by
  intro b
  obtain ⟨a,ha⟩ := cover b
  exact ha ▸ (f.exactness a).mp (h a)

theorem obstruction_pushforward {A B : Type} {P : A → Prop} {Q : B → Prop}
    (f : Bridge P Q) (h : ∃ a, ¬ P a) : ∃ b, ¬ Q b := by
  obtain ⟨a,ha⟩ := h
  exact ⟨f.map a, (transport_complement f a).mp ha⟩

theorem obstruction_pullback {A B : Type} {P : A → Prop} {Q : B → Prop}
    (f : Bridge P Q) (cover : ∀ b, ∃ a, f.map a = b)
    (h : ∃ b, ¬ Q b) : ∃ a, ¬ P a := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨a,ha⟩ := cover b
  exact ⟨a, fun hp => hb (ha ▸ (f.exactness a).mp hp)⟩

/-- An exact bridge without coverage cannot push a universal statement forward. -/
theorem coverage_necessary_example :
    (∃ f : Bridge (fun _ : Unit => True) (fun b : Bool => b = true),
      (∀ a : Unit, True) ∧ ¬ (∀ b : Bool, b = true)) := by
  refine ⟨⟨fun _ => true, fun _ => by simp⟩, fun _ => trivial, ?_⟩
  intro h
  exact Bool.noConfusion (h false)

open ShantiCoexistence.Convergent
def swap : Evidence → Evidence
  | .u => .u
  | .t => .f
  | .f => .t
  | .c => .c

theorem swap_involution (e : Evidence) : swap (swap e) = e := by
  cases e <;> rfl

theorem swap_join (a b : Evidence) : swap (join a b) = join (swap a) (swap b) := by
  cases a <;> cases b <;> rfl

theorem swap_stabilizes (v : Nat → Evidence) (L : Evidence)
    (h : Stabilizes v L) : Stabilizes (fun n => swap (v n)) (swap L) := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun n hn => congrArg swap (hN n hn)⟩

theorem complementary_joint_nonseparable :
    ¬ ∃ f g : Bool → Evidence, ∀ a b, swap (joint a b) = join (f a) (g b) := by
  intro h
  obtain ⟨f,g,h⟩ := h
  apply joint_nonseparable
  refine ⟨fun a => swap (f a), fun b => swap (g b), ?_⟩
  intro a b
  have hh := congrArg swap (h a b)
  rw [swap_involution, swap_join] at hh
  exact hh

theorem complementary_root :
    (∀ e : Evidence, swap (swap e) = e) ∧
    (¬ ∃ f g : Bool → Evidence, ∀ a b, swap (joint a b) = join (f a) (g b)) ∧
    (∀ v L, Stabilizes v L → Stabilizes (fun n => swap (v n)) (swap L)) :=
  ⟨swap_involution, complementary_joint_nonseparable, swap_stabilizes⟩
end ShantiCoexistence.Complementary
