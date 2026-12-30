import Mathlib
import ATK.ObrigacoesMinimas

namespace ATK.MCNF

/-- Typed family labels; they are not interchangeable scalar values. -/
inductive Family where
  | exact | falta | nullValue | noneValue | undefinedValue
  | nanValue | indeterminate | etc | conflict | proofHole
  deriving DecidableEq, Repr

structure NumericFamily (A : Type*) where
  family : Family
  parameters : List String
  origin : String
  admissible : Set A

def refine {A : Type*} (F : NumericFamily A) (P : A → Prop) : NumericFamily A :=
  { F with admissible := {x | x ∈ F.admissible ∧ P x} }

def image {A B : Type*} (f : A → B) (S : Set A) : Set B :=
  {y | ∃ x, x ∈ S ∧ f x = y}

def joint {A B : Type*} (S : Set A) (T : Set B) (R : A → B → Prop) :
    Set (A × B) :=
  {p | p.1 ∈ S ∧ p.2 ∈ T ∧ R p.1 p.2}

theorem refine_subset {A : Type*} (F : NumericFamily A) (P : A → Prop) :
    (refine F P).admissible ⊆ F.admissible := by
  intro x hx
  exact hx.1

theorem image_refine_subset {A B : Type*} (f : A → B)
    (F : NumericFamily A) (P : A → Prop) :
    image f (refine F P).admissible ⊆ image f F.admissible := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, hx.1, rfl⟩

/-- A shared missing parameter cancels, without selecting its value. -/
theorem correlated_subtraction {S : Set ℝ} (hS : S.Nonempty) :
    image (fun x : ℝ => x - x) S = {0} := by
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩
    simp
  · intro hy
    have hy' : y = 0 := by simpa using hy
    obtain ⟨x, hx⟩ := hS
    exact ⟨x, hx, by simp [hy']⟩

/-- Exact output determination requires an actual admissible input. -/
theorem unique_output {A B : Type*} {S : Set A} {f : A → B} {b : B}
    (hS : S.Nonempty) (h : ∀ x ∈ S, f x = b) :
    image f S = {b} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using h x hx
  · intro hy
    have hy' : y = b := by simpa using hy
    obtain ⟨x, hx⟩ := hS
    exact ⟨x, hx, (h x hx).trans hy'.symm⟩

/-- Discrete parameter resolution: a rigorous interval of radius < 1. -/
theorem integer_gap_zero (x y : ℤ) (h : |x-y| < 1) : x = y := by
  have h' := abs_lt.mp h
  omega

/-- One shared parameter is enough to eliminate a quadratic ambiguity. -/
theorem pair_order_recovery {x y : ℝ} (hs : x+y=5) (hp : x*y=6)
    (ho : y<x) : x=3 ∧ y=2 := by
  have h : (x-2)*(x-3)=0 := by
    nlinarith [congrArg (fun z : ℝ => x*z) hs]
  rcases mul_eq_zero.mp h with h2 | h3
  · exfalso
    linarith
  · constructor <;> linarith

/-- Empty search domains cannot establish a positive existence statement. -/
theorem empty_has_no_witness {A : Type*} {S : Set A} (h : S = ∅) :
    ¬ S.Nonempty := by
  rw [h]
  simp

/-- Exclusion is valid only if all genuine counterexamples are covered. -/
theorem exclusion_of_complete_empty {A B : Type*} {bad : A → Prop}
    {S : Set B} (encode : A → B)
    (cover : ∀ x, bad x → encode x ∈ S) (empty : S = ∅) :
    ∀ x, ¬ bad x := by
  intro x hx
  have hm := cover x hx
  rw [empty] at hm
  exact hm

/-- Fiberwise extraction; the quantifier order is preserved. -/
theorem fiber_witness {I A : Type*} {F : I → Set A}
    (h : ∀ i, (F i).Nonempty) :
    ∃ f : I → A, ∀ i, f i ∈ F i := by
  classical
  exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

/-- Positive-cycle gain is exact, not a claim of convergence alone. -/
theorem strict_cycle {d q : ℝ} (hd : 0 ≤ d) (hq : q < 1)
    (h : d ≤ q*d) : d = 0 := by
  by_contra hn
  have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm hn)
  have hh : q*d < 1*d := mul_lt_mul_of_pos_right hq hp
  linarith

/-- Tagged proof holes are separate from numerical candidates. -/
inductive ProofEvidence (P : Prop) where
  | pending : ProofEvidence P
  | established : P → ProofEvidence P
  | refuted : (¬ P) → ProofEvidence P

def Approved {P : Prop} : ProofEvidence P → Prop
  | .established _ => True
  | _ => False

theorem extract {P : Prop} (e : ProofEvidence P) (h : Approved e) : P := by
  cases e with
  | pending => exact False.elim h
  | established p => exact p
  | refuted _ => exact False.elim h

open ATK.ClosedMath Filter Topology

inductive Cut where
  | o1m | o2 | o3 | o4 | o5 | o6 | o7 | o8
  deriving DecidableEq, Repr

def target (M : Models) : Cut → Prop
  | .o1m => Tendsto ATK.Conditional.Riemann.DN atTop (𝓝 0)
  | .o2 => ATK.BealFermatDescent.ExclusaoResidualDescida
  | .o3 => ATK.Conditional.NavierStokes.EnstrophyAPrioriBoundQ M.ns
  | .o4 => ATK.Conditional.PvsNP.SATNotInP M.cx M.sat
  | .o5 => ATK.Conditional.Hodge.MiddleCodimensionQ M.hodge
  | .o6 => ATK.Conditional.BSD.RankOpenQ M.bsd
  | .o7 => ATK.Conditional.BSD.RefinedOpen M.bsd
  | .o8 => ATK.Conditional.YangMills.ConstructiveYM4DQ M.ym

def Inventory (M : Models) := (c : Cut) → ProofEvidence (target M c)

def initial (M : Models) : Inventory M := fun _ => .pending

theorem initial_not_approved (M : Models) (c : Cut) :
    ¬ Approved (initial M c) := by
  simp [initial, Approved]

theorem assemble {M : Models} (e : Inventory M) (h : ∀ c, Approved (e c)) :
    ATK.ObrigacoesMinimas.Obrigacoes M :=
  ⟨extract (e .o1m) (h .o1m), extract (e .o2) (h .o2),
   extract (e .o3) (h .o3), extract (e .o4) (h .o4),
   extract (e .o5) (h .o5), extract (e .o6) (h .o6),
   extract (e .o7) (h .o7), extract (e .o8) (h .o8)⟩

theorem compose {M : Models} (b : ATK.ObrigacoesMinimas.PontesParametricas M)
    (e : Inventory M) (h : ∀ c, Approved (e c)) : SevenStatements M :=
  ATK.ObrigacoesMinimas.closedMath_minimo b (assemble e h)

end ATK.MCNF

#print axioms ATK.MCNF.correlated_subtraction
#print axioms ATK.MCNF.exclusion_of_complete_empty
#print axioms ATK.MCNF.integer_gap_zero
#print axioms ATK.MCNF.strict_cycle
#print axioms ATK.MCNF.compose
