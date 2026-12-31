import ATK.BSDEllipticInfinityTranslate20261230
import ATK.BSDEllipticIntegralFiberSeparation20261230
open Classical WeierstrassCurve WeierstrassCurve.Affine
open ATK.BSDEllipticInfinityTranslate ATK.BSDEllipticIntegralFiberSeparation
open ATK.BSDEllipticValuationComplement ATK.BSDEllipticReductionCollision
namespace ATK.BSDEllipticInertiaFixed
variable {F Γ : Type*} [Field F] [CharZero F] [IsAlgClosed F]
variable [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ)

/-- Two actual points in the infinity fibre with valuation-unit torsion
difference must coincide. No assumption of injective reduction is made. -/
theorem infinity_fibre_torsion_injective {E : Affine v.valuationSubring}
    (hD : v (E.Δ : F) = 1) (n : ℕ) (hn : n ≠ 0)
    (hu : IsUnit (n : v.valuationSubring))
    (P Q : (E.map v.valuationSubring.subtype).Point)
    (hP : InfinityClass v P) (hQ : InfinityClass v Q)
    (ht : n • (P-Q) = 0) : P=Q := by
  have hS := infinity_sub_closed v hD P Q hP hQ
  have hDne : (E.map v.valuationSubring.subtype).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    intro h0
    change (E.Δ : F)=0 at h0
    rw [h0,map_zero] at hD
    exact zero_ne_one hD
  letI : (E.map (algebraMap v.valuationSubring F)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr hDne⟩
  apply sub_eq_zero.mp
  cases hr : P-Q with
  | zero => rfl
  | some x y h =>
    rw [hr] at hS ht
    exact ((ATK.BSDEllipticPrimeToResidueTorsion.nsmul_ne_zero_of_nonintegral_x
      v.valuationSubring E n hn hu x y h (not_le.mpr hS)) ht).elim

section Automorphism
variable {K : Type*} [Field K] [Algebra K F]
variable (E : WeierstrassCurve K)

/-- A coefficient-fixing field automorphism preserving the valuation and
every integral residue fixes every geometric point whose n-multiple is
fixed, for any n that is a valuation unit. This is the actual Kummer
division-point assertion, including the infinity fibre. -/
theorem point_fixed_of_inertia_nsmul_fixed
    (hW : IntegralCoefficients v (E⁄F)) (hD : v ((E⁄F).Δ) = 1)
    (σ : F ≃ₐ[K] F) (hval : ∀ x : F, v (σ x)=v x)
    (hres : ∀ x : F, v x ≤ 1 → v (σ x-x) < 1)
    (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : v.valuationSubring))
    (P : (E⁄F).Point)
    (hfix : n • Point.map σ.toAlgHom P = n • P) :
    Point.map σ.toAlgHom P = P := by
  let W := E⁄F
  let E0 : WeierstrassCurve v.valuationSubring :=
    ⟨⟨W.a₁,hW.a1⟩,⟨W.a₂,hW.a2⟩,⟨W.a₃,hW.a3⟩,⟨W.a₄,hW.a4⟩,⟨W.a₆,hW.a6⟩⟩
  have hD0 : v (E0.Δ : F)=1 := by
    change v (v.valuationSubring.subtype E0.Δ)=1
    rw [← WeierstrassCurve.map_Δ E0 v.valuationSubring.subtype]
    exact hD
  have ht : n • (Point.map σ.toAlgHom P-P)=0 := by rw [nsmul_sub,hfix,sub_self]
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Point.map_some] at ht ⊢
    let h' : W.Nonsingular (σ x) (σ y) := ((E.toAffine.baseChange_nonsingular (f:=σ.toAlgHom) σ.injective _ _).mpr h)
    change Point.some (σ x) (σ y) h' = Point.some x y h
    change n • (Point.some (σ x) (σ y) h' - Point.some x y h)=0 at ht
    by_cases hx : v x ≤ 1
    · have hy := (integral_coordinate_iff v W hW h.1).mp hx
      let x0 : v.valuationSubring := ⟨x,hx⟩
      let y0 : v.valuationSubring := ⟨y,hy⟩
      let x1 : v.valuationSubring := ⟨σ x,by change v (σ x) ≤ 1; rwa [hval]⟩
      let y1 : v.valuationSubring := ⟨σ y,by change v (σ y) ≤ 1; rwa [hval]⟩
      have hxr := (residue_eq_iff_difference_small v x1 x0).2 (hres x hx)
      have hyr := (residue_eq_iff_difference_small v y1 y0).2 (hres y hy)
      exact integral_collision_torsion_injective v (E:=E0) hD0 n hn hu
        (x₁:=x1) (x₂:=x0) (y₁:=y1) (y₂:=y0) h' h hxr hyr ht
    · apply infinity_fibre_torsion_injective v (E:=E0) hD0 n hn hu _ _ _ _ ht
      · change 1 < v (σ x)
        rw [hval]
        exact lt_of_not_ge hx
      · exact lt_of_not_ge hx

/-- The fixed-multiple condition follows directly from the native group map
when the base Kummer point is fixed. -/
theorem kummer_preimage_fixed_of_inertia
    (hW : IntegralCoefficients v (E⁄F)) (hD : v ((E⁄F).Δ) = 1)
    (σ : F ≃ₐ[K] F) (hval : ∀ x : F, v (σ x)=v x)
    (hres : ∀ x : F, v x ≤ 1 → v (σ x-x) < 1)
    (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (n : v.valuationSubring))
    (P Q : (E⁄F).Point)
    (hQ : Point.map σ.toAlgHom Q=Q) (hPQ : n • P=Q) :
    Point.map σ.toAlgHom P=P := by
  apply point_fixed_of_inertia_nsmul_fixed v E hW hD σ hval hres n hn hu P
  rw [← map_nsmul,hPQ,hQ]

end Automorphism

#print axioms infinity_fibre_torsion_injective
#print axioms point_fixed_of_inertia_nsmul_fixed
#print axioms kummer_preimage_fixed_of_inertia
end ATK.BSDEllipticInertiaFixed
