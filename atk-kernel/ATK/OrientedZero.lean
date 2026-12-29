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

end ATK.OrientedZero
#print axioms ATK.OrientedZero.scalar_agreement
#print axioms ATK.OrientedZero.sqrt_zero_exact
#print axioms ATK.OrientedZero.product_sqrt_zero_exact
#print axioms ATK.OrientedZero.positive_inverse
#print axioms ATK.OrientedZero.negative_inverse
#print axioms ATK.OrientedZero.positive_scalar_limit
#print axioms ATK.OrientedZero.negative_scalar_limit
