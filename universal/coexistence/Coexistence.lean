namespace ShantiCoexistence

inductive State where
  | t | f | c
  deriving DecidableEq, Repr

def neg : State → State
  | .t => .f
  | .f => .t
  | .c => .c

def conj : State → State → State
  | .f, _ | _, .f => .f
  | .t, x | x, .t => x
  | .c, .c => .c

def disj : State → State → State
  | .t, _ | _, .t => .t
  | .f, x | x, .f => x
  | .c, .c => .c

def designated : State → Bool
  | .f => false
  | _ => true

theorem neg_involutive (x : State) : neg (neg x) = x := by
  cases x <;> rfl

theorem coexistence_fixed : neg .c = .c := rfl

theorem de_morgan (x y : State) :
    neg (conj x y) = disj (neg x) (neg y) := by
  cases x <;> cases y <;> rfl

theorem non_explosion_witness :
    designated .c = true ∧ designated (neg .c) = true ∧
    designated .f = false := by decide

inductive Frontier where
  | riemann | yangMills | navierStokes | pVsNP | hodge | bsd | beal
  deriving DecidableEq, Repr

-- Internal scenario assignment, not a valuation of classical propositions.
def researchState (_ : Frontier) : State := .c

theorem all_frontiers_coexistent (p : Frontier) :
    researchState p = .c := rfl

theorem frontier_negation_fixed (p : Frontier) :
    neg (researchState p) = researchState p := rfl

end ShantiCoexistence

namespace ShantiCoexistence

-- Evidence coordinates (truth support, falsity support).
def supports : State → Bool × Bool
  | .t => (true,false)
  | .f => (false,true)
  | .c => (true,true)

def produce (p q : Bool) : Option State :=
  match p,q with
  | true,false => some .t
  | false,true => some .f
  | true,true => some .c
  | false,false => none

theorem producer_roundtrip (x : State) :
    produce (supports x).1 (supports x).2 = some x := by cases x <;> rfl

theorem support_injective (x y : State) :
    supports x = supports y → x = y := by
  cases x <;> cases y <;> decide

theorem conj_assoc (x y z : State) :
    conj (conj x y) z = conj x (conj y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem disj_assoc (x y z : State) :
    disj (disj x y) z = disj x (disj y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem absorption (x y : State) : conj x (disj x y) = x := by
  cases x <;> cases y <;> rfl

theorem distribution (x y z : State) :
    conj x (disj y z) = disj (conj x y) (conj x z) := by
  cases x <;> cases y <;> cases z <;> rfl

-- Information join differs from logical disjunction.
def merge : State → State → State
  | .t,.t => .t
  | .f,.f => .f
  | _,_ => .c

theorem merge_conflict : merge .t .f = .c := rfl
theorem merge_assoc (x y z : State) :
    merge (merge x y) z = merge x (merge y z) := by
  cases x <;> cases y <;> cases z <;> rfl

def Carrier (A : Type) := A × State
def liftBinary {A : Type} (op : A → A → A) (x y : Carrier A) : Carrier A :=
  (op x.1 y.1, merge x.2 y.2)

theorem carrier_projection {A : Type} (op : A → A → A) (x y : Carrier A) :
    (liftBinary op x y).1 = op x.1 y.1 := rfl

theorem carrier_coexistence {A : Type} (op : A → A → A) (a b : A) :
    (liftBinary op (a,.t) (b,.f)).2 = .c := rfl

-- Discrete time indexed by integers; no temporal modal claims.
inductive Tense where | past | present | future
def offset : Tense → Int
  | .past => -1
  | .present => 0
  | .future => 1
def observe (v : Int → State) (n : Int) (t : Tense) := v (n + offset t)
theorem present_identity (v : Int → State) (n : Int) :
    observe v n .present = v n := by simp [observe, offset]
theorem coexistence_all_tenses (n : Int) (t : Tense) :
    observe (fun _ => .c) n t = .c := rfl

-- Discrete topology represented by predicates; all subsets are open.
def IsOpen (_ : State → Prop) : Prop := True
theorem open_empty : IsOpen (fun _ => False) := trivial
theorem open_univ : IsOpen (fun _ => True) := trivial
theorem open_inter (u v : State → Prop) :
    IsOpen u → IsOpen v → IsOpen (fun x => u x ∧ v x) := by
  intro _ _; trivial
theorem open_union {I : Type} (u : I → State → Prop) :
    (∀ i, IsOpen (u i)) → IsOpen (fun x => ∃ i, u i x) := by
  intro _; trivial

-- Discrete metric, distinct from Euclidean geometry.
def distance (x y : State) : Nat := if x = y then 0 else 1
theorem distance_zero (x y : State) : distance x y = 0 ↔ x = y := by
  cases x <;> cases y <;> decide
theorem distance_symm (x y : State) : distance x y = distance y x := by
  cases x <;> cases y <;> decide
theorem distance_triangle (x y z : State) :
    distance x z ≤ distance x y + distance y z := by
  cases x <;> cases y <;> cases z <;> decide

-- A finite internal certificate, independent of classical conjectures.
theorem finite_internal_root :
    (∀ x, neg (neg x) = x) ∧
    (∀ x, produce (supports x).1 (supports x).2 = some x) ∧
    (∀ x y z, distance x z ≤ distance x y + distance y z) ∧
    (∀ p, researchState p = .c) :=
  ⟨neg_involutive, producer_roundtrip, distance_triangle, all_frontiers_coexistent⟩

#print axioms finite_internal_root
#print axioms non_explosion_witness

end ShantiCoexistence

namespace ShantiCoexistence

def transport {A B : Type} (f : A → B) (x : Carrier A) : Carrier B :=
  (f x.1, x.2)

theorem transport_state {A B : Type} (f : A → B) (x : Carrier A) :
    (transport f x).2 = x.2 := rfl

theorem transport_comp {A B D : Type} (f : A → B) (g : B → D) (x : Carrier A) :
    transport g (transport f x) = transport (g ∘ f) x := rfl

def Separable {A B : Type} (e : A → B → State) : Prop :=
  ∃ f : A → State, ∃ g : B → State, ∀ a b, e a b = merge (f a) (g b)

def entangle (a b : Bool) : State := if a = b then .t else .f

theorem merge_eq_t (a b : State) : merge a b = .t → a = .t ∧ b = .t := by
  cases a <;> cases b <;> decide

theorem nonseparable : ¬ Separable entangle := by
  intro h
  obtain ⟨f, g, h⟩ := h
  have h0 : merge (f false) (g false) = .t := (h false false).symm
  have h1 : merge (f true) (g true) = .t := (h true true).symm
  have hf := (merge_eq_t _ _ h0).1
  have hg := (merge_eq_t _ _ h1).2
  have hx := h false true
  rw [hf, hg] at hx
  contradiction

theorem internal_structural_witness :
    (∀ x : State, produce (supports x).1 (supports x).2 = some x) ∧
    (∀ x : Carrier Nat, (transport Int.ofNat x).2 = x.2) ∧
    (¬ Separable entangle) ∧
    (∀ p, researchState p = .c) :=
  ⟨producer_roundtrip, transport_state Int.ofNat, nonseparable, all_frontiers_coexistent⟩

#print axioms internal_structural_witness

end ShantiCoexistence

namespace ShantiCoexistence

theorem merge_comm (s t : State) : merge s t = merge t s := by
  cases s <;> cases t <;> rfl

theorem merge_idem (s : State) : merge s s = s := by
  cases s <;> rfl

theorem merge_absorbs_c (s : State) : merge s .c = .c := by
  cases s <;> rfl

theorem lift_associative {A : Type} (op : A → A → A)
    (h : ∀ a b c, op (op a b) c = op a (op b c))
    (x y z : Carrier A) :
    liftBinary op (liftBinary op x y) z =
      liftBinary op x (liftBinary op y z) := by
  exact Prod.ext (h x.1 y.1 z.1) (merge_assoc x.2 y.2 z.2)

theorem transport_binary {A B : Type} (f : A → B)
    (opA : A → A → A) (opB : B → B → B)
    (h : ∀ a b, f (opA a b) = opB (f a) (f b))
    (x y : Carrier A) :
    transport f (liftBinary opA x y) =
      liftBinary opB (transport f x) (transport f y) := by
  exact Prod.ext (h x.1 y.1) rfl

theorem transport_injective {A B : Type} (f : A → B)
    (h : ∀ a b, f a = f b → a = b) (x y : Carrier A)
    (e : transport f x = transport f y) : x = y := by
  have hv : f x.1 = f y.1 := congrArg (fun z : Carrier B => z.1) e
  have hs : x.2 = y.2 := congrArg (fun z : Carrier B => z.2) e
  exact Prod.ext (h x.1 y.1 hv) hs

def NaturalCarrier := Carrier Nat
def IntegerCarrier := Carrier Int

theorem natural_add_associative (x y z : NaturalCarrier) :
    liftBinary Nat.add (liftBinary Nat.add x y) z =
      liftBinary Nat.add x (liftBinary Nat.add y z) :=
  lift_associative Nat.add Nat.add_assoc x y z

theorem integer_add_associative (x y z : IntegerCarrier) :
    liftBinary Int.add (liftBinary Int.add x y) z =
      liftBinary Int.add x (liftBinary Int.add y z) :=
  lift_associative Int.add Int.add_assoc x y z

-- Bounded temporal semantics over the present and the next k instants.
def alwaysRec : Nat → (Nat → State) → State
  | 0, v => v 0
  | k+1, v => conj (v 0) (alwaysRec k (fun i => v (i+1)))

def alwaysWithin (v : Nat → State) (k : Nat) : State := alwaysRec k v

def eventuallyRec : Nat → (Nat → State) → State
  | 0, v => v 0
  | k+1, v => disj (v 0) (eventuallyRec k (fun i => v (i+1)))

def eventuallyWithin (v : Nat → State) (k : Nat) : State := eventuallyRec k v

-- Strong bounded until.
def untilRec : Nat → (Nat → State) → (Nat → State) → State
  | 0, _, q => q 0
  | k+1, p, q =>
    disj (q 0) (conj (p 0) (untilRec k (fun i => p (i+1)) (fun i => q (i+1))))

def untilWithin (p q : Nat → State) (k : Nat) : State := untilRec k p q

-- Since uses the same recurrence over a history indexed backwards.
def sinceWithin (p q : Int → State) (t : Int) (k : Nat) : State :=
  untilWithin (fun i => p (t - Int.ofNat i))
    (fun i => q (t - Int.ofNat i)) k

theorem temporal_duality (v : Nat → State) (k : Nat) :
    neg (alwaysWithin v k) = eventuallyWithin (fun i => neg (v i)) k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    change neg (conj (v 0) (alwaysWithin (fun i => v (i+1)) k)) = disj (neg (v 0)) (eventuallyWithin (fun i => neg (v (i+1))) k)
    exact (de_morgan _ _).trans (congrArg (disj (neg (v 0))) (ih (fun i => v (i+1))))

theorem always_constant_c (k : Nat) :
    alwaysWithin (fun _ => .c) k = .c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change conj .c (alwaysWithin (fun _ => .c) k) = .c
    rw [ih] <;> rfl

theorem eventually_constant_c (k : Nat) :
    eventuallyWithin (fun _ => .c) k = .c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change disj .c (eventuallyWithin (fun _ => .c) k) = .c
    rw [ih] <;> rfl

theorem until_immediate (p q : Nat → State) :
    untilWithin p q 0 = q 0 := rfl

theorem since_immediate (p q : Int → State) (t : Int) :
    sinceWithin p q t 0 = q t := by simp [sinceWithin, untilWithin, untilRec]

end ShantiCoexistence
