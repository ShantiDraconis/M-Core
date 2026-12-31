import ATK.BSDCompletionInertiaRange20261230
import ATK.BSDEllipticSelmerLocalInertiaKernel20261230
import ATK.BSDEllipticNativeInertiaLinear20261230
import ATK.BSDInertiaUnramified20261230
open Classical Field NumberField WeierstrassCurve
open IsDedekindDomain HeightOneSpectrum
open ATK.BSDRefinada ATK.BSDEllipticSelmerQuotient ATK.BSDEllipticSelmerHermite
open ATK.BSDEllipticSelmerLocalInertiaKernel ATK.BSDCompletionLiesOver
open ATK.BSDEllipticLocalSpectralValuation ATK.BSDEllipticNativeInertiaLinear
open scoped NNReal Valued
namespace ATK.BSDEllipticSelmerCompletionConsumer

local instance selmerFieldNumberField (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) (z : selmerZ E n) :
    NumberField (selmerField E n hn z) :=
  @NumberField.mk _ _ inferInstance (selmerField_finite E n hn z)

/-- The final consumer of the inertia lifting step: the genuine affine
Selmer field automorphism vanishes if its native completion automorphism
extends to local geometric inertia. No global Selmer finiteness assumed. -/
theorem affine_aut_eq_one_of_local_extension
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : 0<n)
    (z : selmerZ E n)
    (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : p ∉ ATK.BSDEllipticFiniteBadPlaces.badPlaces E n)
    (w : HeightOneSpectrum (𝓞 (selmerField E n hn z)))
    [w.asIdeal.LiesOver p.asIdeal]
    (τ : selmerField E n hn z ≃ₐ[ℚ] selmerField E n hn z)
    (hτ : ∀ x, w.valuation _ (τ x) = w.valuation _ x)
    (σ : absoluteGaloisGroup (p.adicCompletion ℚ))
    (hr : ∀ x, adicSpectralValuation p x ≤ 1 →
      adicSpectralValuation p (gal σ x-x) < 1)
    (he : ∀ x, gal σ (completionRangeEquiv p w x : AlgebraicClosure (p.adicCompletion ℚ)) =
      (rangeAut p w τ hτ (completionRangeEquiv p w x) : AlgebraicClosure (p.adicCompletion ℚ))) :
    τ = 1 := by
  let L := selmerField E n hn z
  let ι := globalClosureEmbedding p L w
  obtain ⟨hW,hD,hu⟩ := adicSpectralValuation_good_model p E n (Nat.ne_of_gt hn) hp
  have hf := res_mem_affine_fixingSubgroup E n hn z p ι (adicSpectralValuation p)
    hW hD hu σ (adicSpectralValuation_gal p σ) hr
  ext x
  have hfx := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hf (x : AlgebraicClosure ℚ) x.property
  have hres := res_comm ι σ (x : AlgebraicClosure ℚ)
  rw [hfx] at hres
  have hg : ι (x : AlgebraicClosure ℚ) = fieldEmbedding p w x :=
    globalClosureEmbedding_on_field p L w x
  have hgτ : ι ((τ x : L) : AlgebraicClosure ℚ) = fieldEmbedding p w (τ x) :=
    globalClosureEmbedding_on_field p L w (τ x)
  have hx := he (algebraMap L (w.adicCompletion L) x)
  rw [rangeAut_on_image,completedAut_on_field] at hx
  change gal σ (fieldEmbedding p w x) = fieldEmbedding p w (τ x) at hx
  rw [hg,hx] at hres
  exact congrArg Subtype.val ((fieldEmbedding p w).injective hres.symm)

#print axioms affine_aut_eq_one_of_local_extension
end ATK.BSDEllipticSelmerCompletionConsumer
