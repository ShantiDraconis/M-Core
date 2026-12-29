import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace ATK.OrientedZero
open Filter Topology Set

inductive Origin
  | exact | root | productRoot | kernel | limit | residual
  deriving DecidableEq, Repr

/-- The origin is metadata; the mathematical scalar remains exactly zero. -/
structure TaggedZero where
  origin : Origin
  value : ℝ
  vanishes : value = 0

theorem scalar_agreement (a b : TaggedZero) : a.value = b.value :=
  a.vanishes.trans b.vanishes.symm

theorem sqrt_zero_exact : Real.sqrt (0:ℝ)=0 := Real.sqrt_zero
theorem product_sqrt_zero_exact : (0:ℝ)*Real.sqrt 0=0 := zero_mul _

/-- Oriented zeros carry a one-sided limit proof, not an extra scalar. -/
structure PositiveApproach where
  trace : ℕ → ℝ
  tends : Tendsto trace atTop (𝓝[>] (0:ℝ))
structure NegativeApproach where
  trace : ℕ → ℝ
  tends : Tendsto trace atTop (𝓝[<] (0:ℝ))

theorem positive_inverse (a : PositiveApproach) :
    Tendsto (fun n => (a.trace n)⁻¹) atTop atTop :=
  tendsto_inv_nhdsGT_zero.comp a.tends
theorem negative_inverse (a : NegativeApproach) :
    Tendsto (fun n => (a.trace n)⁻¹) atTop atBot :=
  tendsto_inv_nhdsLT_zero.comp a.tends
theorem positive_scalar_limit (a : PositiveApproach) :
    Tendsto a.trace atTop (𝓝 0) := a.tends.mono_right inf_le_left
theorem negative_scalar_limit (a : NegativeApproach) :
    Tendsto a.trace atTop (𝓝 0) := a.tends.mono_right inf_le_left


/-- Distinct mathematical origins, indexed by the actual quantity.
    These are not distinct real scalars. -/
inductive ZeroQuality
  | cardinal | diofantine | arithmeticRank | algebraicCycle
  | computational | variational | spectral | energetic | residual | kernel
  deriving DecidableEq, Repr

/-- A qualified exact zero is a proposition with a proof about the
    actual value, not a replacement literal and not a guessed tag. -/
structure QualifiedZero {α : Type*} [Zero α] (quality : ZeroQuality) (value : α) : Prop where
  vanishes : value = 0

theorem qualified_iff {α : Type*} [Zero α] (q : ZeroQuality) (v : α) :
    QualifiedZero q v ↔ v = 0 := ⟨fun h => h.vanishes, fun h => ⟨h⟩⟩

theorem qualified_change_of_representation {α : Type*} [Zero α] {q : ZeroQuality}
    {v w : α} (h : v = w) : QualifiedZero q v ↔ QualifiedZero q w := by
  rw [h]

/-- Zero signs are represented by evidence of orientation. Neither
    of these constructors claims that a finite trace value is zero. -/
inductive OrientedRealZero where
  | exact : TaggedZero → OrientedRealZero
  | fromPositive : PositiveApproach → OrientedRealZero
  | fromNegative : NegativeApproach → OrientedRealZero

noncomputable def OrientedRealZero.scalar : OrientedRealZero → ℝ
  | .exact z => z.value
  | .fromPositive _ => 0
  | .fromNegative _ => 0

theorem OrientedRealZero.scalar_vanishes (z : OrientedRealZero) :
    z.scalar = 0 := by
  cases z with
  | exact z => exact z.vanishes
  | fromPositive _ => rfl
  | fromNegative _ => rfl

theorem oriented_sides_distinct (p : PositiveApproach) (n : NegativeApproach) :
    OrientedRealZero.fromPositive p ≠ OrientedRealZero.fromNegative n := by
  intro h
  cases h

theorem positive_approach_nonzero_eventually (p : PositiveApproach) :
    ∀ᶠ n in atTop, 0 < p.trace n := by
  exact p.tends.eventually self_mem_nhdsWithin

theorem negative_approach_nonzero_eventually (p : NegativeApproach) :
    ∀ᶠ n in atTop, p.trace n < 0 := by
  exact p.tends.eventually self_mem_nhdsWithin

#print axioms qualified_iff
#print axioms qualified_change_of_representation
#print axioms OrientedRealZero.scalar_vanishes
#print axioms oriented_sides_distinct
#print axioms positive_approach_nonzero_eventually
#print axioms negative_approach_nonzero_eventually

end ATK.OrientedZero
#print axioms ATK.OrientedZero.scalar_agreement
#print axioms ATK.OrientedZero.sqrt_zero_exact
#print axioms ATK.OrientedZero.product_sqrt_zero_exact
#print axioms ATK.OrientedZero.positive_inverse
#print axioms ATK.OrientedZero.negative_inverse
#print axioms ATK.OrientedZero.positive_scalar_limit
#print axioms ATK.OrientedZero.negative_scalar_limit
