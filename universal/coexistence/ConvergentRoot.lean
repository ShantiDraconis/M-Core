import UniversalSets

namespace ShantiCoexistence.Convergent

inductive Evidence where
  | u | t | f | c
  deriving DecidableEq, Repr

def join : Evidence → Evidence → Evidence
  | .u, x | x, .u => x
  | .t, .t => .t
  | .f, .f => .f
  | _, _ => .c

def rank : Evidence → Nat
  | .u => 0
  | .t | .f => 1
  | .c => 2

def embed : State → Evidence
  | .t => .t
  | .f => .f
  | .c => .c

theorem join_assoc (a b c : Evidence) :
    join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem join_comm (a b : Evidence) : join a b = join b a := by
  cases a <;> cases b <;> rfl

theorem join_idem (a : Evidence) : join a a = a := by
  cases a <;> rfl

theorem embed_merge (a b : State) :
    embed (merge a b) = join (embed a) (embed b) := by
  cases a <;> cases b <;> rfl

theorem unknown_distinct (s : State) : embed s ≠ Evidence.u := by
  cases s <;> decide

theorem rank_monotone (a b : Evidence) : rank a ≤ rank (join a b) := by
  cases a <;> cases b <;> decide

theorem rank_bound (a : Evidence) : rank a ≤ 2 := by
  cases a <;> decide

theorem same_rank_join (a b : Evidence)
    (h : rank a = rank (join a b)) : a = join a b := by
  cases a <;> cases b <;> first | contradiction | decide

def Accumulative (v : Nat → Evidence) : Prop :=
  ∀ m n, m ≤ n → join (v m) (v n) = v n

def Stabilizes (v : Nat → Evidence) (L : Evidence) : Prop :=
  ∃ N : Nat, ∀ n ≥ N, v n = L

theorem accumulation_stabilizes (v : Nat → Evidence) (h : Accumulative v) :
    ∃ L, Stabilizes v L := by
  classical
  by_cases hc : ∃ n, v n = Evidence.c
  · obtain ⟨N, hN⟩ := hc
    refine ⟨.c, N, ?_⟩
    intro n hn
    have hh := h N n hn
    rw [hN] at hh
    cases he : v n <;> simp [he, join] at hh ⊢
  · by_cases ht : ∃ n, v n = Evidence.t
    · obtain ⟨N, hN⟩ := ht
      refine ⟨.t, N, ?_⟩
      intro n hn
      have hh := h N n hn
      rw [hN] at hh
      have hnC : v n ≠ Evidence.c := fun e => hc ⟨n, e⟩
      cases he : v n <;> simp [he, join] at hh hnC ⊢
    · by_cases hf : ∃ n, v n = Evidence.f
      · obtain ⟨N, hN⟩ := hf
        refine ⟨.f, N, ?_⟩
        intro n hn
        have hh := h N n hn
        rw [hN] at hh
        have hnC : v n ≠ Evidence.c := fun e => hc ⟨n, e⟩
        have hnT : v n ≠ Evidence.t := fun e => ht ⟨n, e⟩
        cases he : v n <;> simp [he, join] at hh hnC hnT ⊢
      · refine ⟨.u, 0, ?_⟩
        intro n _
        have hnC : v n ≠ Evidence.c := fun e => hc ⟨n, e⟩
        have hnT : v n ≠ Evidence.t := fun e => ht ⟨n, e⟩
        have hnF : v n ≠ Evidence.f := fun e => hf ⟨n, e⟩
        cases he : v n <;> simp [he] at hnC hnT hnF ⊢

theorem limit_unique (v : Nat → Evidence) (a b : Evidence)
    (ha : Stabilizes v a) (hb : Stabilizes v b) : a = b := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  exact (hm (max m n) (Nat.le_max_left m n)).symm.trans
    (hn (max m n) (Nat.le_max_right m n))

inductive Certification where
  | indeterminate | proven | refuted | conflicting
  deriving DecidableEq, Repr

/-- Boolean flags are routing metadata, not proof terms. -/
def route : Evidence → Bool → Bool → Certification
  | .u, _, _ => .indeterminate
  | .c, _, _ => .conflicting
  | .t, true, false => .proven
  | .f, false, true => .refuted
  | _, _, _ => .indeterminate

theorem conflict_never_promoted (p q : Bool) :
    route .c p q = .conflicting := rfl

theorem unknown_never_promoted (p q : Bool) :
    route .u p q = .indeterminate := rfl

theorem proven_gate (e : Evidence) (p q : Bool) :
    route e p q = .proven → e = .t ∧ p = true ∧ q = false := by
  cases e <;> cases p <;> cases q <;> decide

theorem refuted_gate (e : Evidence) (p q : Bool) :
    route e p q = .refuted → e = .f ∧ p = false ∧ q = true := by
  cases e <;> cases p <;> cases q <;> decide

/-- Actual terminal evidence is a proposition, never a Boolean claim. -/
def UniversalWitness {D : Type} (P : D → Prop) : Prop := ∀ x, P x
def ExistentialWitness {D : Type} (P : D → Prop) : Prop := ∃ x, ¬ P x

theorem witnesses_incompatible {D : Type} (P : D → Prop) :
    UniversalWitness P → ExistentialWitness P → False := by
  intro hp hn
  obtain ⟨x, hx⟩ := hn
  exact hx (hp x)

theorem obstruction_duality {D : Type} (P : D → Prop) :
    (¬ UniversalWitness P) ↔ ExistentialWitness P := by
  classical
  constructor
  · intro h
    exact Classical.byContradiction (fun hn => h (fun x =>
      Classical.byContradiction (fun hx => hn ⟨x, hx⟩)))
  · intro h hp
    exact witnesses_incompatible P hp h

/-- Joint Boolean equality cannot be factored into independent evidence joins. -/
def joint (a b : Bool) : Evidence := embed (entangle a b)

theorem join_eq_t (a b : Evidence) (h : join a b = .t) :
    (a = .u ∨ a = .t) ∧ (b = .u ∨ b = .t) := by
  cases a <;> cases b <;> first | contradiction | decide

theorem joint_nonseparable :
    ¬ ∃ f g : Bool → Evidence, ∀ a b, joint a b = join (f a) (g b) := by
  intro h
  obtain ⟨f, g, h⟩ := h
  have h0 : join (f false) (g false) = .t := (h false false).symm
  have h1 : join (f true) (g true) = .t := (h true true).symm
  have hf := (join_eq_t _ _ h0).1
  have hg := (join_eq_t _ _ h1).2
  have hx := h false true
  cases hf with
  | inl a =>
    cases hg with
    | inl b => rw [a,b] at hx; contradiction
    | inr b => rw [a,b] at hx; contradiction
  | inr a =>
    cases hg with
    | inl b => rw [a,b] at hx; contradiction
    | inr b => rw [a,b] at hx; contradiction

theorem convergent_internal_root :
    (∀ v, Accumulative v → ∃ L, Stabilizes v L) ∧
    (¬ ∃ f g : Bool → Evidence, ∀ a b, joint a b = join (f a) (g b)) ∧
    (∀ p q, route .c p q = .conflicting) ∧
    (∀ p q, route .u p q = .indeterminate) :=
  ⟨accumulation_stabilizes, joint_nonseparable,
    conflict_never_promoted, unknown_never_promoted⟩

end ShantiCoexistence.Convergent
