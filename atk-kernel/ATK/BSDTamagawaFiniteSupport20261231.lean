import ATK.BSDEllipticFiniteBadPlaces20261230

open Classical WeierstrassCurve IsDedekindDomain HeightOneSpectrum NumberField
open ATK.BSDRefinada ATK.BSDEllipticFiniteBadPlaces

namespace ATK.BSDTamagawaFiniteSupport

/-- No multiplier is required for support of the Tamagawa product.
The set includes the denominators and discriminant of the original equation. -/
noncomputable def tamagawaBadPlaces (E : WeierstrassCurve ℚ) :
    Finset (HeightOneSpectrum (𝓞 ℚ)) := (badPlaces_finite E 1).toFinset

theorem tamagawa_factor_eq_one_outside (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ tamagawaBadPlaces E) :
    fatorTamagawa E v = 1 := by
  apply fatorTamagawa_of_good
  apply (good_and_n_unit_outside_badPlaces E 1 (by decide) v ?_).1
  simpa only [tamagawaBadPlaces,Set.Finite.mem_toFinset] using hv

/-- The exact global product in the original refined BSD formula is now a
finite product over the explicit finite bad-reduction support. -/
theorem tamagawa_eq_explicit_finite_prod (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    tamagawa E = ∏ v ∈ tamagawaBadPlaces E, fatorTamagawa E v := by
  apply tamagawa_eq_prod
  intro v hv
  apply (good_and_n_unit_outside_badPlaces E 1 (by decide) v ?_).1
  simpa only [tamagawaBadPlaces,Set.Finite.mem_toFinset] using hv

theorem tamagawa_mulSupport_finite (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (Function.mulSupport (fatorTamagawa E)).Finite := by
  apply (tamagawaBadPlaces E).finite_toSet.subset
  intro v hv
  by_contra hn
  exact hv (tamagawa_factor_eq_one_outside E v hn)

#print axioms tamagawa_factor_eq_one_outside
#print axioms tamagawa_eq_explicit_finite_prod
#print axioms tamagawa_mulSupport_finite

end ATK.BSDTamagawaFiniteSupport
