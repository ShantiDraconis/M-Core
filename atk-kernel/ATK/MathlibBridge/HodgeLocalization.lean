import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Analysis.Complex.Basic

namespace ATK.MathlibBridge.HodgeLocalization

variable {A S : Type*} [CommRing A] [CommRing S]
  [Algebra ℂ A] [Algebra ℂ S] [Algebra A S] [IsScalarTower ℂ A S]
  (g : A) [IsLocalization.Away g S]

/-- A complex point extends across localization if its denominator is nonzero. -/
noncomputable def extendPoint (f : A →ₐ[ℂ] ℂ) (hf : f g ≠ 0) :
    S →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom g (isUnit_iff_ne_zero.mpr hf)

theorem extendPoint_restrict (f : A →ₐ[ℂ] ℂ) (hf : f g ≠ 0) (a : A) :
    extendPoint (S := S) g f hf (algebraMap A S a) = f a := by
  simp [extendPoint]

end ATK.MathlibBridge.HodgeLocalization

#print axioms ATK.MathlibBridge.HodgeLocalization.extendPoint_restrict
