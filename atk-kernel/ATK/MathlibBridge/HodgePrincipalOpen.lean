import ATK.MathlibBridge.HodgeLocalization

namespace ATK.MathlibBridge.HodgePrincipalOpen
open ATK.MathlibBridge.HodgeLocalization

variable {A S : Type*} [CommRing A] [CommRing S]
  [Algebra ℂ A] [Algebra ℂ S] [Algebra A S] [IsScalarTower ℂ A S]
  (g : A) [IsLocalization.Away g S]

include g in
theorem unique_extension (f h : S →ₐ[ℂ] ℂ)
    (he : ∀ a : A, f (algebraMap A S a) = h (algebraMap A S a)) :
    f = h := by
  apply IsLocalization.algHom_ext (Submonoid.powers g)
  ext a
  exact he a

noncomputable def restrictPoint (f : S →ₐ[ℂ] ℂ) :
    {h : A →ₐ[ℂ] ℂ // h g ≠ 0} :=
  ⟨f.comp (Algebra.algHom ℂ A S), by
    change f (algebraMap A S g) ≠ 0
    exact isUnit_iff_ne_zero.mp
      (IsUnit.map f.toRingHom (IsLocalization.Away.algebraMap_isUnit g))⟩

set_option maxHeartbeats 800000 in
noncomputable def pointEquiv :
    (S →ₐ[ℂ] ℂ) ≃ {h : A →ₐ[ℂ] ℂ // h g ≠ 0} where
  toFun := restrictPoint g
  invFun h := extendPoint (S := S) g h.val h.property
  left_inv f := by
    apply unique_extension g
    intro a
    exact extendPoint_restrict (S := S) g (restrictPoint g f).val (restrictPoint g f).property a
  right_inv h := by
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    exact extendPoint_restrict (S := S) g h.val h.property a

end ATK.MathlibBridge.HodgePrincipalOpen

#print axioms ATK.MathlibBridge.HodgePrincipalOpen.unique_extension
#print axioms ATK.MathlibBridge.HodgePrincipalOpen.pointEquiv

