import ATK.BSDEllipticAffineField20261230
open Field Classical Filter Topology

namespace ATK.BSDEllipticSelmerHermite
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient
open ATK.BSDEllipticSelmerAffineRepresentation ATK.BSDEllipticUniversalKummer
open ATK.BSDEllipticAffineField
open scoped IntermediateField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n)

theorem selmerZ_torsion (z : selmerZ E n) (σ : absoluteGaloisGroup ℚ) :
    n • (z.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ=0 := by
  have hz : n • z.val=0 := z.property.2
  exact congrArg (fun f : cociclos E => (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ) hz

noncomputable def selmerField (z : selmerZ E n) : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  affineField E n hn z.val (selmerZ_torsion E n z)

theorem selmerField_finite (z : selmerZ E n) : FiniteDimensional ℚ (selmerField E n hn z) :=
  affineField_finite E n hn z.val (selmerZ_torsion E n z)

noncomputable def selmerDiscriminant (z : selmerZ E n) : ℤ :=
  letI := selmerField_finite E n hn z
  letI : NumberField (selmerField E n hn z) := @NumberField.mk _ _ inferInstance (selmerField_finite E n hn z)
  NumberField.discr (selmerField E n hn z)

theorem selmer_field_cocycle_eq (z : selmerZ E n)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [IsGalois ℚ L]
    (hle : selmerField E n hn z ≤ L)
    (σ τ : absoluteGaloisGroup ℚ)
    (h : AlgEquiv.restrictNormalHom L σ = AlgEquiv.restrictNormalHom L τ) :
    (z.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ =
      (z.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) τ := by
  let r := affineRepresentation E n z.val (selmerZ_torsion E n z)
  let f : absoluteGaloisGroup ℚ →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictNormalHom L
  have hf : f σ=f τ := h
  have hm : τ⁻¹*σ ∈ L.fixingSubgroup := by
    rw [← L.restrictNormalHom_ker]
    change f (τ⁻¹*σ)=1
    rw [map_mul,map_inv,hf,inv_mul_cancel]
  have hk : L.fixingSubgroup ≤ r.ker := by
    rw [← affineField_fixingSubgroup E n hn z.val (selmerZ_torsion E n z)]
    exact IntermediateField.fixingSubgroup_le hle
  have hker : r (τ⁻¹*σ)=1 := hk hm
  rw [map_mul,map_inv] at hker
  have he : r σ=r τ := by
    calc r σ = r τ * ( (r τ)⁻¹*r σ) := by group
         _ = r τ := by rw [hker,mul_one]
  have hf := congrArg (fun a => a.left) he
  exact congrArg (fun x : Multiplicative (TorsionPoint E n) => (Multiplicative.toAdd x).val) hf

/-- A uniform bound on discriminants of the actual affine fields implies the
finiteness of the actual Selmer cocycles, hence of the actual Selmer quotient.
Only the arithmetic discriminant bound remains, not a finiteness premise. -/
theorem finite_selmer_cocycles_of_uniform_discriminant
    (D : ℕ) (hD : ∀ z : selmerZ E n, |selmerDiscriminant E n hn z| ≤ D) :
    Finite (selmerZ E n) := by
  classical
  let S := {K : {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F} |
    haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
    |NumberField.discr K| ≤ D}
  have hS : S.Finite := NumberField.finite_of_discr_bdd (AlgebraicClosure ℚ) D
  letI : Finite S := hS
  letI (K : S) : FiniteDimensional ℚ (K.val.val) := K.val.property
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := ⨆ K : S, K.val.val
  letI : FiniteDimensional ℚ M := by dsimp [M]; infer_instance
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.normalClosure ℚ M (AlgebraicClosure ℚ)
  letI : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ M (AlgebraicClosure ℚ)
  letI : IsGalois ℚ L := IsGalois.normalClosure ℚ M (AlgebraicClosure ℚ)
  have hle (z : selmerZ E n) : selmerField E n hn z ≤ L := by
    let K : {F : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ F} :=
      ⟨selmerField E n hn z,selmerField_finite E n hn z⟩
    have hK : K∈S := hD z
    calc _ = K.val := rfl
         _ ≤ M := le_iSup (fun K : S => K.val.val) (⟨K,hK⟩ : S)
         _ ≤ L := IntermediateField.le_normalClosure M
  letI : Finite (TorsionPoint E n) := pontosBar_n_torsion_finite E n hn
  let lift (σ : L ≃ₐ[ℚ] L) := Classical.choose (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) σ)
  have hlift (σ : L ≃ₐ[ℚ] L) : AlgEquiv.restrictNormalHom L (lift σ)=σ :=
    Classical.choose_spec (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) σ)
  let code (z : selmerZ E n) (σ : L ≃ₐ[ℚ] L) : TorsionPoint E n :=
    ⟨(z.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) (lift σ),selmerZ_torsion E n z (lift σ)⟩
  apply Finite.of_injective code
  intro z z' hz
  apply Subtype.ext
  apply Subtype.ext
  funext σ
  let τ := AlgEquiv.restrictNormalHom L σ
  have he := congrArg (fun f => (f τ).val) hz
  change (z.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) (lift τ)=
    (z'.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) (lift τ) at he
  calc (z.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ =
       (z.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) (lift τ) :=
         selmer_field_cocycle_eq E n hn z L (hle z) σ (lift τ) (hlift τ).symm
    _ = (z'.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) (lift τ) := he
    _ = (z'.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ :=
         selmer_field_cocycle_eq E n hn z' L (hle z') (lift τ) σ (hlift τ)

theorem finite_selmer_of_uniform_discriminant
    (D : ℕ) (hD : ∀ z : selmerZ E n, |selmerDiscriminant E n hn z| ≤ D) :
    Finite (EllipticSelmer E n) := by
  letI : Finite (selmerZ E n) := finite_selmer_cocycles_of_uniform_discriminant E n hn D hD
  exact Finite.of_surjective (QuotientAddGroup.mk' _)
    (QuotientAddGroup.mk'_surjective _)

#print axioms selmerZ_torsion
#print axioms selmer_field_cocycle_eq
#print axioms finite_selmer_cocycles_of_uniform_discriminant
#print axioms finite_selmer_of_uniform_discriminant
end ATK.BSDEllipticSelmerHermite

