import ATK.BSDEllipticSpectralResidueLift20261231
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.Topology.LocallyConstant.Basic

open scoped NNReal
open Classical Filter Topology
open ATK.BSDEllipticLocalSpectralValuation ATK.BSDEllipticSpectralResidueLift
namespace ATK.BSDEllipticAbsoluteResidueLift
noncomputable section

section Tower
variable (K A B C : Type*) [NontriviallyNormedField K] [CompleteSpace K]
  [IsUltrametricDist K] [Field A] [Field B] [Field C]
  [Algebra K A] [Algebra K B] [Algebra K C]
  [Algebra.IsAlgebraic K A] [Algebra.IsAlgebraic K B] [Algebra.IsAlgebraic K C]
  [Algebra A B] [Algebra B C] [Algebra A C]
  [IsScalarTower K A B] [IsScalarTower K B C] [IsScalarTower K A C]
  [IsScalarTower A B C]

instance spectralValuationRing_tower :
    IsScalarTower (VL K A) (VL K B) (VL K C) :=
  IsScalarTower.of_algebraMap_eq fun x => Subtype.ext
    (IsScalarTower.algebraMap_apply A B C (x:A))

instance spectralResidueQuotient_tower :
    IsScalarTower (VL K A ⧸ IsLocalRing.maximalIdeal (VL K A))
      (VL K B ⧸ IsLocalRing.maximalIdeal (VL K B))
      (VL K C ⧸ IsLocalRing.maximalIdeal (VL K C)) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ (algebraMap (VL K A) (VL K C) x) =
    Ideal.Quotient.mk _ (algebraMap (VL K B) (VL K C) (algebraMap (VL K A) (VL K B) x))
  rw [← IsScalarTower.algebraMap_apply]

end Tower

section Absolute
variable (K L F : Type*) [NontriviallyNormedField K] [CompleteSpace K]
  [IsUltrametricDist K] [Field L] [Field F]
  [Algebra K L] [Algebra K F] [Algebra.IsAlgebraic K L] [Algebra.IsAlgebraic K F]
  [Algebra L F] [IsScalarTower K L F] [IsGalois L F]

instance finiteGaloisIntermediateField_scalarTower_K (N : FiniteGaloisIntermediateField L F) :
    IsScalarTower K N F := IsScalarTower.of_algebraMap_eq fun x => rfl

instance finiteGaloisIntermediateField_isAlgebraic_K (N : FiniteGaloisIntermediateField L F) :
    Algebra.IsAlgebraic K N := Algebra.IsAlgebraic.tower_bot K N F

/-- On each actual finite normal intermediate field the desired automorphism
of the full residue field is matched by a genuine automorphism of the whole
algebraic normal extension, using the finite residue lift. -/
theorem finite_residue_match
    (N : FiniteGaloisIntermediateField L F)
    (φ : Gal((VL K F ⧸ IsLocalRing.maximalIdeal (VL K F))/(VL K L ⧸ IsLocalRing.maximalIdeal (VL K L)))) :
    ∃ σ : Gal(F/L), ∀ x : VL K N,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (VL K F)) (σ • (algebraMap (VL K N) (VL K F) x)) =
      φ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (VL K F)) (algebraMap (VL K N) (VL K F) x)) := by
  let A := VL K L
  let B := VL K N
  let C := VL K F
  let P := IsLocalRing.maximalIdeal A
  let Q := IsLocalRing.maximalIdeal B
  obtain ⟨ψ,hψ⟩ := Ideal.Quotient.exists_algEquiv_fixedPoint_quotient_under
    Gal(N/L) (IsLocalRing.maximalIdeal (VL K L)) (IsLocalRing.maximalIdeal (VL K N)) φ
  obtain ⟨τ,hτ⟩ := spectral_residue_automorphism_lifts K L N ψ
  obtain ⟨σ,hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F:=L) (K₁:=N) F τ
  refine ⟨σ,?_⟩
  intro x
  have heq : σ • algebraMap B C x = algebraMap B C (τ • x) := by
    apply Subtype.ext
    change σ (algebraMap N F (x:N)) = algebraMap N F (τ (x:N))
    rw [← hσ]
    exact (σ.restrictNormal_commutes N (x:N)).symm
  rw [heq]
  change algebraMap (B ⧸ Q) ((C ⧸ IsLocalRing.maximalIdeal C)) (Ideal.Quotient.mk Q (τ • x)) =
    φ (algebraMap (B ⧸ Q) ((C ⧸ IsLocalRing.maximalIdeal C)) (Ideal.Quotient.mk Q x))
  rw [hτ x,hψ]

/-- Integral-coordinate orbit maps are locally constant in the actual Krull
topology; no topology on the algebraic closure is required. -/
theorem integral_orbit_locallyConstant (x : VL K F) :
    IsLocallyConstant (fun σ : Gal(F/L) => σ • x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have hOpen : IsOpen (MulAction.stabilizer Gal(F/L) (x:F) : Set Gal(F/L)) :=
    stabilizer_isOpen_of_isIntegral (K:=L) (x:F)
  have hU := hOpen.preimage (continuous_const.mul continuous_id :
    Continuous (fun τ : Gal(F/L) => σ⁻¹*τ))
  have hm : σ ∈ (fun τ : Gal(F/L) => σ⁻¹*τ) ⁻¹'
      (MulAction.stabilizer Gal(F/L) (x:F) : Set Gal(F/L)) := by simp
  filter_upwards [hU.mem_nhds hm] with τ hτ
  apply Subtype.ext
  change (σ⁻¹*τ) • (x:F) = (x:F) at hτ
  change τ • (x:F) = σ • (x:F)
  calc
    τ • (x:F) = (σ*(σ⁻¹*τ)) • (x:F) := by rw [← mul_assoc,mul_inv_cancel,one_mul]
    _ = σ • ((σ⁻¹*τ) • (x:F)) := mul_smul _ _ _
    _ = σ • (x:F) := congrArg (fun z : F => σ • z) hτ

/-- Surjectivity on the full residue field, obtained by finite normal
approximation and compactness of the actual absolute (Krull) Galois group. -/
theorem absolute_residue_automorphism_lifts
    (φ : Gal((VL K F ⧸ IsLocalRing.maximalIdeal (VL K F))/(VL K L ⧸ IsLocalRing.maximalIdeal (VL K L)))) :
    ∃ σ : Gal(F/L), ∀ x : VL K F,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (VL K F)) (σ • x) = φ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (VL K F)) x) := by
  let C := VL K F
  let T : C → Set Gal(F/L) := fun x => {σ |
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal C) (σ • x) = φ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal C) x)}
  have hclosed (x : C) : IsClosed (T x) := by
    have hloc := (integral_orbit_locallyConstant K L F x).comp (Ideal.Quotient.mk (IsLocalRing.maximalIdeal C))
    exact hloc.isClosed_fiber _
  have hfinite (s : Finset C) : (⋂ x ∈ s, T x).Nonempty := by
    let b : Finset F := s.image Subtype.val
    let N := FiniteGaloisIntermediateField.adjoin L (b : Set F)
    obtain ⟨σ,hσ⟩ := finite_residue_match K L F N φ
    refine ⟨σ,Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => ?_⟩
    have hxn : (x:F) ∈ N.toIntermediateField :=
      FiniteGaloisIntermediateField.subset_adjoin L (b : Set F) (by
        exact Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    let xN : N := ⟨x,hxn⟩
    have hxv : spectralValuation K N xN ≤ 1 := by
      rw [← spectralValuation_tower K N F xN]
      exact x.property
    let z : VL K N := ⟨xN,hxv⟩
    have he : algebraMap (VL K N) C z = x := Subtype.ext rfl
    have hh := hσ z
    rwa [he] at hh
  obtain ⟨σ,hσ⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  exact ⟨σ,fun x => Set.mem_iInter.mp hσ x⟩

end Absolute

#print axioms finite_residue_match
#print axioms integral_orbit_locallyConstant
#print axioms absolute_residue_automorphism_lifts

end
end ATK.BSDEllipticAbsoluteResidueLift
