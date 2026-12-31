import ATK.BSDEllipticAbsoluteResidueLift20261231
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open scoped NNReal
open Classical
open ATK.BSDEllipticLocalSpectralValuation ATK.BSDEllipticSpectralResidueLift
open ATK.BSDEllipticAbsoluteResidueLift ATK.BSDEllipticReductionCollision

namespace ATK.BSDEllipticAbsoluteInertiaExtension
noncomputable section
variable (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- Extend an intermediate-field automorphism to the actual algebraic closure,
using a separate algebraic closure to keep the original and twisted scalar actions distinct. -/
theorem intermediate_aut_extends
    (M : IntermediateField K (AlgebraicClosure K)) (τ : M ≃ₐ[K] M) :
    ∃ σ : Gal(AlgebraicClosure K/K), ∀ x : M, σ (x : AlgebraicClosure K) = (τ x : AlgebraicClosure K) := by
  let F := AlgebraicClosure K
  let G := AlgebraicClosure M
  letI : IsAlgClosure M F := ⟨inferInstance,inferInstance⟩
  let eM : G ≃ₐ[M] F := IsAlgClosure.equiv M G F
  let e : G ≃ₐ[K] F := eM.restrictScalars K
  let f : M →ₐ[K] G := e.symm.toAlgHom.comp (M.val.comp τ.toAlgHom)
  letI : Algebra M G := f.toRingHom.toAlgebra
  let g : F →ₐ[M] G := IsAlgClosed.lift
  let h : F →ₐ[K] F := e.toAlgHom.comp (g.restrictScalars K)
  let σ := AlgEquiv.ofBijective h (AlgHom.normal_bijective K F F h)
  refine ⟨σ,fun x => ?_⟩
  change e (g (algebraMap M F x)) = _
  rw [g.commutes]
  exact e.apply_symm_apply _

/-- A genuine inertia automorphism of an intermediate field extends to a
genuine inertia automorphism of the entire algebraic closure: first extend
the field automorphism, then correct its residue action by the already
certified absolute residue surjectivity. -/
theorem absolute_inertia_extension [CharZero K]
    (M : IntermediateField K (AlgebraicClosure K)) (τ : M ≃ₐ[K] M)
    (hτ : ∀ x : M, spectralValuation K M x ≤ 1 →
      spectralValuation K M (τ x-x) < 1) :
    ∃ σ : Gal(AlgebraicClosure K/K),
      (∀ x : M, σ (x:AlgebraicClosure K) = (τ x:AlgebraicClosure K)) ∧
      ∀ x : AlgebraicClosure K, spectralValuation K _ x ≤ 1 →
        spectralValuation K _ (σ x-x) < 1 := by
  let F := AlgebraicClosure K
  letI : IsAlgClosure M F := ⟨inferInstance,inferInstance⟩
  obtain ⟨σ0,hσ0⟩ := intermediate_aut_extends K M τ
  let V := VL K F
  let W := VL K M
  let Q := IsLocalRing.maximalIdeal V
  let P := IsLocalRing.maximalIdeal W
  let a : V ≃+* V := MulSemiringAction.toRingEquiv Gal(F/K) V σ0
  have hcomap : Ideal.comap a Q = Q := by
    ext x
    rw [Ideal.mem_comap]
    change a x ∈ IsLocalRing.maximalIdeal V ↔ x ∈ IsLocalRing.maximalIdeal V
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff,mem_nonunits_iff,
      (Valuation.valuationSubring.integers (spectralValuation K F)).isUnit_iff_valuation_eq_one,
      (Valuation.valuationSubring.integers (spectralValuation K F)).isUnit_iff_valuation_eq_one]
    change ¬ spectralValuation K F (σ0 (x:F)) = 1 ↔ ¬ spectralValuation K F (x:F)=1
    rw [spectralValuation_gal]
  have hmap : Q = Ideal.map a Q := by
    calc
      Q = Ideal.map a (Ideal.comap a Q) := (Ideal.map_comap_eq_self_of_equiv a Q).symm
      _ = Ideal.map a Q := congrArg (Ideal.map a) hcomap
  let ψ : (V ⧸ Q) ≃+* (V ⧸ Q) := Ideal.quotientEquiv Q Q a hmap
  have hψ (x : V) : ψ (Ideal.Quotient.mk Q x) = Ideal.Quotient.mk Q (a x) :=
    Ideal.quotientEquiv_mk Q Q a hmap x
  let φ : (V ⧸ Q) ≃ₐ[W ⧸ P] (V ⧸ Q) := AlgEquiv.ofRingEquiv (f:=ψ) (by
    intro r
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective r
    change ψ (Ideal.Quotient.mk Q (algebraMap W V z)) =
      Ideal.Quotient.mk Q (algebraMap W V z)
    rw [hψ]
    apply (residue_eq_iff_difference_small (spectralValuation K F) _ _).2
    change spectralValuation K F (σ0 ((z:M):F) - ((z:M):F)) < 1
    rw [hσ0]
    change spectralValuation K F (algebraMap M F (τ (z:M)-(z:M))) < 1
    rw [spectralValuation_tower]
    exact hτ (z:M) z.property)
  obtain ⟨δ,hδ⟩ := absolute_residue_automorphism_lifts K M F φ.symm
  let σ := δ.restrictScalars K * σ0
  refine ⟨σ,?_,?_⟩
  · intro x
    change δ (σ0 (x:F)) = (τ x:F)
    rw [hσ0]
    exact δ.commutes (τ x)
  · intro x hx
    let z : V := ⟨x,hx⟩
    have hδ' := hδ (a z)
    have hcomp : Ideal.Quotient.mk Q (δ • a z) = Ideal.Quotient.mk Q z := by
      change Ideal.Quotient.mk Q (δ • a z) = _
      rw [hδ']
      change φ.symm (ψ (Ideal.Quotient.mk Q z)) = _
      exact φ.symm_apply_apply _
    have hsmall := (residue_eq_iff_difference_small (spectralValuation K F) (δ • a z) z).1 hcomp
    exact hsmall

#print axioms intermediate_aut_extends
#print axioms absolute_inertia_extension
end
end ATK.BSDEllipticAbsoluteInertiaExtension
