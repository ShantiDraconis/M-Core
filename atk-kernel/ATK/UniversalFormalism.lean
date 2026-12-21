import Lean

namespace ShantiDraconis.Trabalho.UniversalFormalism

universe u v w

-- Typed operators and algebraic operations.
def opId (x : α) : α := x
def opCompose (g : β → γ) (f : α → β) : α → γ := fun x => g (f x)

theorem operator_left_identity (f : α → β) : opCompose opId f = f := rfl
theorem operator_right_identity (f : α → β) : opCompose f opId = f := rfl
theorem operator_associativity (f : α → β) (g : β → γ) (h : γ → δ) :
    opCompose h (opCompose g f) = opCompose (opCompose h g) f := rfl

theorem operation_add_associativity (a b c : Nat) : (a+b)+c = a+(b+c) :=
  Nat.add_assoc a b c
theorem operation_add_commutativity (a b : Nat) : a+b = b+a := Nat.add_comm a b
theorem operation_distributivity (a b c : Nat) : a*(b+c) = a*b+a*c :=
  Nat.mul_add a b c
theorem operation_zero_absorbs (a : Nat) : a*0 = 0 := Nat.mul_zero a

-- Constants and finite vectors with a typed coordinate domain.
def cZero : Nat := 0
def cOne : Nat := 1
abbrev VectorN (n : Nat) := Fin n → Nat
def vzero (n : Nat) : VectorN n := fun _ => cZero
def vadd {n : Nat} (a b : VectorN n) : VectorN n := fun i => a i + b i
def vscale {n : Nat} (k : Nat) (a : VectorN n) : VectorN n := fun i => k * a i

theorem constants_distinct : cZero ≠ cOne := by decide
theorem vector_zero_identity {n : Nat} (a : VectorN n) : vadd a (vzero n) = a := by
  funext i
  simp [vadd, vzero, cZero]
theorem vector_add_associativity {n : Nat} (a b c : VectorN n) :
    vadd (vadd a b) c = vadd a (vadd b c) := by
  funext i
  exact Nat.add_assoc (a i) (b i) (c i)
theorem vector_scalar_identity {n : Nat} (a : VectorN n) : vscale cOne a = a := by
  funext i
  simp [vscale, cOne]
theorem vector_scalar_distributivity {n : Nat} (k : Nat) (a b : VectorN n) :
    vscale k (vadd a b) = vadd (vscale k a) (vscale k b) := by
  funext i
  exact Nat.mul_add k (a i) (b i)

-- Discrete time, measured residuals, and sufficient convergence hypotheses.
abbrev Time := Nat
abbrev Residual := Time → Nat
def NonIncreasing (r : Residual) : Prop := ∀ t, r (t+1) ≤ r t
def StrictUntilZero (r : Residual) : Prop := ∀ t, 0 < r t → r (t+1) < r t

theorem time_composition (t a b : Time) : (t+a)+b = t+(a+b) := Nat.add_assoc t a b
theorem zero_persists (r : Residual) (h : NonIncreasing r) (t : Time)
    (hz : r t = 0) : r (t+1) = 0 := by
  have hstep := h t
  omega
theorem zero_tail (r : Residual) (h : NonIncreasing r) (t : Time)
    (hz : r t = 0) (k : Nat) : r (t+k) = 0 := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have hk := zero_persists r h (t+k) ih
    exact hk
theorem terminal_within_initial (r : Residual) (hm : NonIncreasing r)
    (hs : StrictUntilZero r) : r (r 0) = 0 := by
  have hb : ∀ t, r t ≤ r 0 - t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      change r (t+1) ≤ r 0 - (t+1)
      by_cases hz : r t = 0
      · have hnext := zero_persists r hm t hz
        omega
      · have hpos : 0 < r t := Nat.pos_of_ne_zero hz
        have hnext := hs t hpos
        omega
  have hx := hb (r 0)
  omega

-- Grammar as words and sound derivations; semiosis as a typed interpretation.
abbrev Word (A : Type u) := List A
def concat (x y : Word A) : Word A := x ++ y
def interpret (f : A → B) (s : Word A) : Word B := s.map f
def Recognizes (grammar : Word A → Prop) (s : Word A) : Prop := grammar s
def GrammarSound (grammar : Word A → Prop) (meaning : Word B → Prop)
    (f : A → B) : Prop := ∀ s, Recognizes grammar s → meaning (interpret f s)

theorem grammar_concat_identity (s : Word A) : concat s [] = s := by simp [concat]
theorem grammar_concat_associativity (a b c : Word A) :
    concat (concat a b) c = concat a (concat b c) := List.append_assoc a b c
theorem semiotic_compositionality (f : A → B) (x y : Word A) :
    interpret f (concat x y) = concat (interpret f x) (interpret f y) := by
  simp [interpret, concat, List.map_append]
theorem semiotic_soundness (grammar : Word A → Prop) (meaning : Word B → Prop)
    (f : A → B) (h : GrammarSound grammar meaning f) (s : Word A)
    (hs : Recognizes grammar s) : meaning (interpret f s) := h s hs

-- Sets as predicates; exact inclusion and relational composition.
abbrev PredSet (A : Type u) := A → Prop
def Includes (a b : PredSet A) : Prop := ∀ x, a x → b x
def Intersection (a b : PredSet A) : PredSet A := fun x => a x ∧ b x
def Union (a b : PredSet A) : PredSet A := fun x => a x ∨ b x
def RelCompose (r : A → B → Prop) (s : B → C → Prop) : A → C → Prop :=
  fun a c => ∃ b, r a b ∧ s b c

theorem set_inclusion_transitive (a b c : PredSet A) (h : Includes a b)
    (k : Includes b c) : Includes a c := fun x hx => k x (h x hx)
theorem set_intersection_inclusion (a b : PredSet A) : Includes (Intersection a b) a :=
  fun _ h => h.1
theorem set_union_inclusion (a b : PredSet A) : Includes a (Union a b) :=
  fun _ h => Or.inl h
theorem relation_composition_witness (r : A → B → Prop) (s : B → C → Prop)
    (a : A) (b : B) (c : C) (h : r a b) (k : s b c) : RelCompose r s a c :=
  ⟨b, h, k⟩

-- Numeric carriers and congruence classes. Modulus zero is not used for bounds.
def naturalToInteger (n : Nat) : Int := Int.ofNat n
def SameClass (m a b : Nat) : Prop := a % m = b % m
def ClassOf (m a : Nat) : PredSet Nat := fun b => SameClass m a b

theorem numeric_embedding_injective (a b : Nat)
    (h : naturalToInteger a = naturalToInteger b) : a = b := by
  exact Int.ofNat.inj h
theorem class_reflexive (m a : Nat) : SameClass m a a := rfl
theorem class_symmetric (m a b : Nat) (h : SameClass m a b) : SameClass m b a := Eq.symm h
theorem class_transitive (m a b c : Nat) (h : SameClass m a b) (k : SameClass m b c) :
    SameClass m a c := Eq.trans h k
theorem class_representative_bound (m a : Nat) (hm : 0 < m) : a % m < m :=
  Nat.mod_lt a hm
theorem parity_partition (a : Nat) : a % 2 = 0 ∨ a % 2 = 1 := by
  have h := Nat.mod_lt a (by decide : 0 < 2)
  omega

-- Rational embedding, constructive classes and evidence status.
def integerToRational (n : Int) : Rat := Rat.ofInt n
def PrimeClass (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n
def CompositeClass (n : Nat) : Prop := ∃ d, 1 < d ∧ d < n ∧ d ∣ n

theorem rational_embedding_injective (a b : Int)
    (h : integerToRational a = integerToRational b) : a = b := by
  exact congrArg Rat.num h

theorem prime_composite_disjoint (n : Nat) (hp : PrimeClass n) :
    ¬ CompositeClass n := by
  intro hc
  obtain ⟨d, hd, hdn, hdiv⟩ := hc
  have h := hp.2 d hdiv
  omega

inductive EvidenceStatus where
  | verified | falsified | coexistence | unresolved
  deriving DecidableEq, Repr

def evidenceStatus (pro contra : Bool) : EvidenceStatus :=
  match pro, contra with
  | true, false => .verified
  | false, true => .falsified
  | true, true => .coexistence
  | false, false => .unresolved

theorem evidence_verified_iff (pro contra : Bool) :
    evidenceStatus pro contra = .verified ↔ pro = true ∧ contra = false := by
  cases pro <;> cases contra <;> decide

theorem evidence_unresolved_iff (pro contra : Bool) :
    evidenceStatus pro contra = .unresolved ↔ pro = false ∧ contra = false := by
  cases pro <;> cases contra <;> decide

theorem evidence_coexistence_not_verified :
    evidenceStatus true true ≠ .verified := by decide

def countdown (n : Nat) : Residual := fun t => n-t

theorem countdown_nonincreasing (n : Nat) : NonIncreasing (countdown n) := by
  intro t
  dsimp [countdown]
  omega
theorem countdown_strict (n : Nat) : StrictUntilZero (countdown n) := by
  intro t h
  dsimp [countdown] at *
  omega
theorem countdown_terminal (n : Nat) : countdown n n = 0 := by
  simp [countdown]

-- Direct closure cannot manufacture a witness.
def DirectRoot (Witness : Type u) (Valid : Witness → Prop) := { w : Witness // Valid w }

theorem direct_root_iff (Witness : Type u) (Valid : Witness → Prop) :
    Nonempty (DirectRoot Witness Valid) ↔ ∃ w, Valid w := by
  constructor
  · intro h
    exact h.elim (fun w => ⟨w.val, w.property⟩)
  · intro h
    exact h.elim (fun w hw => ⟨⟨w, hw⟩⟩)

-- A non-increasing residual alone does not imply termination.
theorem constant_residual_counterexample :
    ∃ r : Residual, NonIncreasing r ∧ ∀ t, r t ≠ 0 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro t
    exact Nat.le_refl 1
  · intro t
    exact Nat.one_ne_zero

end ShantiDraconis.Trabalho.UniversalFormalism
