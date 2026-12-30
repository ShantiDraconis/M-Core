import ATK.BSDEllipticLocalSpectralValuation20261231
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
open scoped NNReal
open Classical
open ATK.BSDEllipticLocalSpectralValuation
namespace ATK.BSDEllipticSpectralResidueLift

variable (K L M : Type*) [NontriviallyNormedField K] [CompleteSpace K]
  [IsUltrametricDist K] [Field L] [Field M] [Algebra K L] [Algebra K M]
  [Algebra.IsAlgebraic K L] [Algebra.IsAlgebraic K M]
  [Algebra L M] [IsScalarTower K L M]

noncomputable abbrev VL := (spectralValuation K L).valuationSubring
noncomputable abbrev VM := (spectralValuation K M).valuationSubring

theorem spectralValuation_tower (x : L) :
    spectralValuation K M (algebraMap L M x) = spectralValuation K L x :=
  NNReal.eq (spectralNorm.eq_of_tower x).symm

instance spectralTower_hasExtension :
    (spectralValuation K L).HasExtension (spectralValuation K M) where
  val_isEquiv_comap x y := by
    change spectralValuation K L x ≤ spectralValuation K L y ↔
      spectralValuation K M (algebraMap L M x) ≤ spectralValuation K M (algebraMap L M y)
    rw [spectralValuation_tower K L M,spectralValuation_tower K L M]

/-- The actual finite Galois group over the intermediate field acts on the
spectral valuation ring by restricting its existing field automorphisms. -/
noncomputable instance spectralGalAction : MulSemiringAction Gal(M/L) (VM K M) where
  smul σ x := ⟨σ x, by
    change spectralValuation K M (σ x) ≤ 1
    rw [← show spectralValuation K M ((σ.restrictScalars K) x) = spectralValuation K M (σ x) from rfl,
      spectralValuation_gal]
    exact x.property⟩
  one_smul x := Subtype.ext rfl
  mul_smul σ τ x := Subtype.ext rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_add σ x y := Subtype.ext (map_add σ (x:M) (y:M))
  smul_one σ := Subtype.ext (map_one σ)
  smul_mul σ x y := Subtype.ext (map_mul σ (x:M) (y:M))

@[simp] theorem spectralGalAction_coe (σ : Gal(M/L)) (x : VM K M) :
    ((σ • x : VM K M) : M) = σ (x:M) := rfl

instance spectralGal_commutes :
    SMulCommClass Gal(M/L) (VL K L) (VM K M) where
  smul_comm σ a b := by
    apply Subtype.ext
    simp only [Algebra.smul_def, spectralGalAction_coe]
    change σ (algebraMap L M (a:L)* (b:M)) =
      algebraMap L M (a:L)*σ (b:M)
    rw [map_mul,σ.commutes]

instance spectralGal_invariant [IsGalois L M] :
    Algebra.IsInvariant (VL K L) (VM K M) Gal(M/L) where
  isInvariant x hx := by
    have hh : ∀ σ : Gal(M/L), σ • (x:M)=(x:M) := fun σ =>
      congrArg Subtype.val (hx σ)
    obtain ⟨y,hy⟩ := Algebra.IsInvariant.isInvariant (A:=L) (G:=Gal(M/L)) (x:M) hh
    have hyint : spectralValuation K L y ≤ 1 := by
      rw [← spectralValuation_tower K L M y,hy]
      exact x.property
    exact ⟨⟨y,hyint⟩,Subtype.ext hy⟩

/-- Every automorphism of the finite residue extension lifts to a genuine
Galois automorphism over the intermediate local field. The residue condition
is on the whole finite valuation ring, not an abstract external action. -/
theorem spectral_residue_automorphism_lifts [FiniteDimensional L M] [IsGalois L M]
    (φ : (VM K M ⧸ IsLocalRing.maximalIdeal (VM K M)) ≃ₐ[
      VL K L ⧸ IsLocalRing.maximalIdeal (VL K L)]
      (VM K M ⧸ IsLocalRing.maximalIdeal (VM K M))) :
    ∃ σ : Gal(M/L), ∀ x : VM K M,
      Ideal.Quotient.mk _ (σ • x) = φ (Ideal.Quotient.mk _ x) := by
  let P := IsLocalRing.maximalIdeal (VL K L)
  let Q := IsLocalRing.maximalIdeal (VM K M)
  obtain ⟨σ,hσ⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(M/L) P Q φ
  refine ⟨σ.val,?_⟩
  intro x
  rw [← hσ]
  rfl

#print axioms spectralValuation_tower
#print axioms spectralGal_invariant
#print axioms spectral_residue_automorphism_lifts
end ATK.BSDEllipticSpectralResidueLift
