import ATK.BSDCompletionEmbedding20261230
import ATK.BSDEllipticLocalSpectralValuation20261231
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
open Classical IsDedekindDomain HeightOneSpectrum NumberField
open Filter Topology
open scoped NNReal
open WithZeroMulInt
open scoped WithZero
open scoped Valued
open ATK.BSDEllipticLocalSpectralValuation
namespace ATK.BSDCompletionLiesOver
variable {L : Type*} [Field L] [NumberField L] [Algebra ℚ L]
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 L))
variable [w.asIdeal.LiesOver v.asIdeal]

/-- The native adic topology and the spectral topology on the embedded
finite extension have the same convergent powers. This compares valuations
without falsely identifying their different normalizations. -/
theorem completionEmbedding_lt_one (x : w.adicCompletion L) :
    spectralValuation (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
      (completionEmbedding v w x) < 1 ↔
      (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰) x < 1 := by
  let B := v.adicCompletion ℚ
  let C := w.adicCompletion L
  let A := AlgebraicClosure B
  letI := completionAlgebra v w
  letI := completion_finite v w
  letI : ContinuousSMul B C := continuousSMul_of_algebraMap _ _ (completionMap_continuous v w)
  letI : NormedField A := spectralNorm.normedField B A
  letI : NormedAlgebra B A := spectralNorm.normedAlgebra B A
  let j : C →ₐ[B] A := completionEmbedding v w
  have hj : IsClosedEmbedding j := LinearMap.isClosedEmbedding_of_injective
    (f:=j.toLinearMap) (LinearMap.ker_eq_bot.mpr j.injective)
  have h := hj.tendsto_nhds_iff (g:=fun n : ℕ => x^n) (l:=atTop) (x:=0)
  have hpow : Tendsto (fun n : ℕ => x^n) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (j x)^n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_pow,map_zero] using h
  rw [tendsto_pow_atTop_nhds_zero_iff_norm_lt_one,
    tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hpow
  change ‖j x‖ < 1 ↔ _
  rw [←hpow]
  exact Valued.toNormedField.norm_lt_one_iff

theorem completionEmbedding_le_one (x : w.adicCompletion L) :
    spectralValuation (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
      (completionEmbedding v w x) ≤ 1 ↔
      (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰) x ≤ 1 := by
  letI := completionAlgebra v w
  let j := completionEmbedding v w
  let V := spectralValuation (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
  let W : Valuation (w.adicCompletion L) ℤᵐ⁰ := Valued.v
  change V (j x) ≤ 1 ↔ W x ≤ 1
  by_cases hx : x = 0
  · simp [hx]
  have h := completionEmbedding_lt_one v w x⁻¹
  change V (j x⁻¹) < 1 ↔ W x⁻¹ < 1 at h
  rw [map_inv₀ j, V.map_inv, W.map_inv] at h
  have hv : 0 < V (j x) := pos_iff_ne_zero.mpr (by simpa using hx)
  have hw : 0 < W x := pos_iff_ne_zero.mpr (by simpa using hx)
  rw [inv_lt_one₀,inv_lt_one₀] at h
  · simpa only [not_lt] using not_congr h
  · exact hw
  · exact hv

/-- Transport the residue-triviality of the actual completed automorphism
into the local algebraic closure, retaining both thresholds. -/
theorem completionEmbedding_residue_small
    (τ : L ≃ₐ[ℚ] L)
    (hτ : ∀ x : L, w.valuation L (τ x) = w.valuation L x)
    (hr : ∀ a : L, w.valuation L a ≤ 1 → w.valuation L (τ a-a) < 1)
    (x : w.adicCompletion L)
    (hx : spectralValuation (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
      (completionEmbedding v w x) ≤ 1) :
    spectralValuation (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))
      (completionEmbedding v w (completedAut w τ hτ x) - completionEmbedding v w x) < 1 := by
  letI := completionAlgebra v w
  let j := completionEmbedding v w
  change spectralValuation _ _ (j (completedAut w τ hτ x) - j x) < 1
  rw [←map_sub]
  exact (completionEmbedding_lt_one v w _).mpr
    (completedAut_residue_small w τ hτ hr x ((completionEmbedding_le_one v w x).mp hx))

#print axioms completionEmbedding_residue_small
#print axioms completionEmbedding_lt_one
#print axioms completionEmbedding_le_one
end ATK.BSDCompletionLiesOver
