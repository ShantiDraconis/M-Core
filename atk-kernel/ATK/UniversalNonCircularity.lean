import Mathlib

namespace Shanti.NonCircularity

structure RigidCore (V : Type) where
  depends : V → V → Prop
  rank : V → ℕ
  decreases : ∀ {a b}, depends a b → rank b < rank a

inductive Chain {V : Type} (E : V → V → Prop) : V → V → Prop
  | edge {a b} : E a b → Chain E a b
  | join {a b c} : Chain E a b → Chain E b c → Chain E a c

theorem chain_decreases {V : Type} (K : RigidCore V) {a b : V}
    (h : Chain K.depends a b) : K.rank b < K.rank a := by
  induction h with
  | edge h => exact K.decreases h
  | join _ _ ih₁ ih₂ => exact lt_trans ih₂ ih₁

theorem no_cycle {V : Type} (K : RigidCore V) (a : V) :
    ¬ Chain K.depends a a := by
  intro h
  exact (lt_irrefl _) (chain_decreases K h)

structure SemanticCore (V : Type) where
  rigid : RigidCore V
  meaning : V → Prop

def Transfer (P Q : Prop) := P → Q
def compose {P Q R : Prop} (f : Transfer P Q) (g : Transfer Q R) :
    Transfer P R := fun p => g (f p)

def anchor {P Q : Prop} (h : P) (f : Transfer P Q) : Q := f h

def Witness (P : Prop) : Type := PSum P (¬ P)

theorem incompatible {P : Prop} (p : P) (n : ¬ P) : False := n p

def restrict {V W : Type} (K : RigidCore V) (f : W → V) : RigidCore W where
  depends a b := K.depends (f a) (f b)
  rank a := K.rank (f a)
  decreases h := K.decreases h

abbrev NumericVector (n : ℕ) := Fin n → ℝ
def Nonnegative {n : ℕ} (x : NumericVector n) : Prop := ∀ i, 0 ≤ x i
def ZeroVector {n : ℕ} (x : NumericVector n) : Prop := ∀ i, x i = 0
def PositiveCoordinate {n : ℕ} (x : NumericVector n) : Prop := ∃ i, 0 < x i

theorem zero_excludes_positive {n : ℕ} {x : NumericVector n}
    (h : ZeroVector x) : ¬ PositiveCoordinate x := by
  rintro ⟨i, hi⟩
  rw [h i] at hi
  exact (lt_irrefl 0) hi

#print axioms chain_decreases
#print axioms no_cycle
#print axioms zero_excludes_positive
end Shanti.NonCircularity
