import ATK.BSDEllipticNativeInertiaLinear20261230
import ATK.BSDEllipticAffineField20261230
open Classical Field NumberField WeierstrassCurve WeierstrassCurve.Affine
open ATK.BSDRefinada ATK.BSDEllipticSelmerAffineRepresentation
open ATK.BSDEllipticAffineField ATK.BSDEllipticNativeInertiaLinear
open ATK.BSDEllipticValuationComplement
namespace ATK.BSDEllipticAffineLinearDescent

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n)
variable (g : cociclos E) (hg : ∀ σ, n • (g : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ=0)

/-- Every geometric torsion point is fixed by the kernel of the affine
representation, because the right-hand factor is the actual linear action. -/
theorem affine_kernel_fixes_torsion (T : TorsionPoint E n) (σ : absoluteGaloisGroup ℚ)
    (hσ : σ ∈ (affineRepresentation E n g hg).ker) :
    acao E σ T.val=T.val := by
  have hh := congrArg SemidirectProduct.right (MonoidHom.mem_ker.mp hσ)
  change torsionAutRepresentation E n σ=1 at hh
  have he := DFunLike.congr_fun hh (Multiplicative.ofAdd T)
  exact congrArg (fun T' : Multiplicative (TorsionPoint E n) => (Multiplicative.toAdd T').val) he

/-- The actual torsion coordinates descend to the finite affine fixed field.
This is a concrete point with both coordinates in that field, not an
assumption about a splitting field. -/
theorem torsion_descends_affineField (T : TorsionPoint E n) :
    ∃ Q : (E⁄(affineField E n hn g hg)).Point,
      Point.map (affineField E n hn g hg).val Q=T.val ∧ n • Q=0 := by
  let L := affineField E n hn g hg
  have hfix : ∀ σ ∈ (affineRepresentation E n g hg).ker, acao E σ T.val=T.val :=
    affine_kernel_fixes_torsion E n g hg T
  have ht : n • T.val=0 := T.property
  change ∃ Q : (E⁄L).Point, Point.map L.val Q=T.val ∧ n • Q=0
  generalize hT : T.val=t at hfix ht ⊢
  cases t with
  | zero => exact ⟨0,rfl,by simp⟩
  | some x y h =>
    have hxy : ∀ σ ∈ (affineRepresentation E n g hg).ker,
        gal σ x=x ∧ gal σ y=y := by
      intro σ hσ
      have he := hfix σ hσ
      unfold acao at he
      rw [Point.map_some,Point.some.injEq] at he
      exact he
    have hx : x∈L := (IntermediateField.mem_fixedField_iff
      (affineClosedKernel E n hn g hg).toSubgroup x).mpr (fun σ hσ => (hxy σ hσ).1)
    have hy : y∈L := (IntermediateField.mem_fixedField_iff
      (affineClosedKernel E n hn g hg).toSubgroup y).mpr (fun σ hσ => (hxy σ hσ).2)
    let x0 : L := ⟨x,hx⟩
    let y0 : L := ⟨y,hy⟩
    let h0 : (E⁄L).Nonsingular x0 y0 :=
      (E.toAffine.baseChange_nonsingular (f:=L.val) L.val.injective x0 y0).mp h
    let Q : (E⁄L).Point := Point.some x0 y0 h0
    have he : Point.map L.val Q=Point.some x y h := rfl
    refine ⟨Q,he,?_⟩
    apply (Point.map_injective (W' := E.toAffine) L.val)
    rw [map_nsmul,he,ht,map_zero]

/-- Global ideal inertia kills the *linear* component of the affine
representation. The translation component is not claimed here. -/
theorem native_inertia_kills_affine_linear
    (σ : absoluteGaloisGroup ℚ) :
    let L := affineField E n hn g hg
    letI : NumberField L := @NumberField.mk _ _ inferInstance (affineField_finite E n hn g hg)
    letI : IsGalois ℚ L := affineField_galois E n hn g hg
    ∀ (P : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
      galRestrict ℤ ℚ L (𝓞 L) (AlgEquiv.restrictNormalHom L σ) ∈
        P.asIdeal.inertia ((𝓞 L) ≃ₐ[ℤ] (𝓞 L)) →
      IntegralCoefficients (P.valuation L) (E⁄L) →
      P.valuation L ((E⁄L).Δ)=1 →
      IsUnit (n:(P.valuation L).valuationSubring) →
      (affineRepresentation E n g hg σ).right=1 := by
  dsimp only
  let L := affineField E n hn g hg
  letI : NumberField L := @NumberField.mk _ _ inferInstance (affineField_finite E n hn g hg)
  letI : IsGalois ℚ L := affineField_galois E n hn g hg
  intro P hσ hW hD hu
  change torsionAutRepresentation E n σ=1
  ext T
  change acao E σ T.val=T.val
  obtain ⟨Q,hQ,ht⟩ := torsion_descends_affineField E n hn g hg T
  let τ := AlgEquiv.restrictNormalHom L σ
  have hfix : Point.map τ.toAlgHom Q=Q := by
    apply native_inertia_fixes_torsion P E τ hσ hW hD n (Nat.ne_of_gt hn) hu Q
    letI : DecidableEq L := Classical.decEq L
    apply (Point.map_injective (W' := E.toAffine) L.val)
    rw [map_nsmul,map_zero]
    change Point.map L.val Q=T.val at hQ
    rw [hQ]
    exact T.property
  rw [←hQ]
  unfold acao
  have hcomp : ((gal σ).restrictScalars ℚ).toAlgHom.comp L.val = L.val.comp τ.toAlgHom := by
    ext x
    exact (AlgEquiv.restrictNormalHom_apply L σ x).symm
  rw [Point.map_map,hcomp,←Point.map_map]
  congr 1

set_option pp.fullNames true
#print axioms affine_kernel_fixes_torsion
#print axioms torsion_descends_affineField
#print axioms native_inertia_kills_affine_linear
end ATK.BSDEllipticAffineLinearDescent
