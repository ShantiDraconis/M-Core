import ATK.HodgeOfficialResidual
import Mathlib.AlgebraicGeometry.AffineScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ATK.HodgeOficial ATK.HodgeOfficialCycleLinear ATK.HodgeOfficialVanishing
open ATK.HodgeAnalitico

namespace ATK.HodgePointCycle

/-- Actual H₀ of a singleton, computed by the singular homology functor. -/
noncomputable def Hsing0Equiv (T : TopCat.{0}) [Unique T] :
    Hsing T 0 ≃ₗ[ℚ] ℚ := by
  letI : TotallyDisconnectedSpace T :=
    ⟨fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  exact (AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) T ≪≫
    coproductUniqueIso (fun _ : T => ModuleCat.of ℚ ℚ)).toLinearEquiv

/-- Generator of actual rational H⁰, as the dual of singular H₀. -/
noncomputable def H0generator (T : TopCat.{0}) [Unique T] : H2p T 0 :=
  (Hsing0Equiv T).toLinearMap

theorem H0generator_ne_zero (T : TopCat.{0}) [Unique T] :
    H0generator T ≠ 0 := by
  intro h
  have h' := congrArg (fun f : H2p T 0 => f ((Hsing0Equiv T).symm 1)) h
  simp [H0generator] at h'

theorem H0generated (T : TopCat.{0}) [Unique T] (α : H2p T 0) :
    ∃ a : ℚ, a • H0generator T = α := by
  let e := Hsing0Equiv T
  refine ⟨α (e.symm 1), ?_⟩
  ext x
  have hx : x = e x • e.symm 1 := by
    apply e.injective
    simp
  change α (e.symm 1) * e x = α x
  conv_rhs => rw [hx]
  rw [map_smul]
  change _ = e x * α (e.symm 1)
  ring

/-- Codimension of every actual point of Spec ℂ is zero: localizing a field
at its unique prime adds no elements. -/
theorem spec_complex_stalk_dim_zero (x : Spec (CommRingCat.of ℂ)) :
    ringKrullDim ((Spec (CommRingCat.of ℂ)).presheaf.stalk x) = 0 := by
  let p : PrimeSpectrum ℂ := x
  let R := Localization.AtPrime p.asIdeal
  let e : ℂ ≃+* R := RingEquiv.ofBijective (algebraMap ℂ R)
    (Field.localization_map_bijective (M := p.asIdeal.primeCompl) (by simp))
  let e' := (Spec.stalkIso (CommRingCat.of ℂ) p).commRingCatIsoToRingEquiv
  exact e'.ringKrullDim.trans (e.symm.ringKrullDim.trans Order.krullDim_eq_zero_of_unique)

/-- Actual algebraic cycle supported at the unique point of Spec ℂ. -/
noncomputable def specPointCycle (a : ℚ) :
    AlgebraicCycle (Spec (CommRingCat.of ℂ)) ℚ := by
  classical
  exact Function.locallyFinsuppWithin.single default a

theorem specPointCycle_mem (a : ℚ) :
    specPointCycle a ∈ CiclosCodim (Spec (CommRingCat.of ℂ)) 0 :=
  fun x _ => spec_complex_stalk_dim_zero x

theorem specPointCycle_eval (a : ℚ) :
    specPointCycle a default = a := by
  classical
  simp [specPointCycle]

/-- Explicit actual cycle-class map in degree zero for the point:
the coefficient of the algebraic point times the topological H⁰ generator.
No abstract surjectivity hypothesis is used. -/
noncomputable def specPointCl (T : TopCat.{0}) [Unique T] :
    AlgebraicCycle (Spec (CommRingCat.of ℂ)) ℚ →ₗ[ℚ] H2p T 0 where
  toFun z := z default • H0generator T
  map_add' z w := by
    change (z default + w default) • H0generator T = _
    rw [add_smul]
  map_smul' a z := by
    change (a • z default) • H0generator T = _
    rw [smul_smul]
    rfl

theorem specPointCl_surjective (T : TopCat.{0}) [Unique T] (α : H2p T 0) :
    ∃ z ∈ CiclosCodim (Spec (CommRingCat.of ℂ)) 0, specPointCl T z = α := by
  obtain ⟨a,ha⟩ := H0generated T α
  refine ⟨specPointCycle a, specPointCycle_mem a, ?_⟩
  change specPointCycle a default • H0generator T = α
  rw [specPointCycle_eval]
  exact ha

theorem specPointCl_nonzero (T : TopCat.{0}) [Unique T] :
    specPointCl T (specPointCycle 1) ≠ 0 := by
  change specPointCycle 1 default • H0generator T ≠ 0
  rw [specPointCycle_eval, one_smul]
  exact H0generator_ne_zero T

/-- The actual analytic projective point, not an arbitrary model. -/
noncomputable def PN0point : PN 0 :=
  Projectivization.mk ℂ (fun _ => 1) (by
    intro h
    have h' := congrFun h 0
    norm_num at h')

noncomputable local instance : Unique (PN 0) where
  default := PN0point
  uniq _ := PN_zero_subsingleton.elim _ _

theorem SpecComplex_PN0_positive_case :
    ∃ z ∈ CiclosCodim (Spec (CommRingCat.of ℂ)) 0,
      specPointCl (TopCat.of (PN 0)) z ≠ 0 := by
  exact ⟨specPointCycle 1, specPointCycle_mem 1, specPointCl_nonzero _⟩

theorem SpecComplex_PN0_all_H0 (α : H2p (TopCat.of (PN 0)) 0) :
    ∃ z ∈ CiclosCodim (Spec (CommRingCat.of ℂ)) 0,
      specPointCl (TopCat.of (PN 0)) z = α :=
  specPointCl_surjective _ α

end ATK.HodgePointCycle

#print axioms ATK.HodgePointCycle.Hsing0Equiv
#print axioms ATK.HodgePointCycle.H0generator_ne_zero
#print axioms ATK.HodgePointCycle.H0generated
#print axioms ATK.HodgePointCycle.spec_complex_stalk_dim_zero
#print axioms ATK.HodgePointCycle.specPointCycle_mem
#print axioms ATK.HodgePointCycle.specPointCycle_eval
#print axioms ATK.HodgePointCycle.specPointCl_surjective
#print axioms ATK.HodgePointCycle.specPointCl_nonzero

#print axioms ATK.HodgePointCycle.SpecComplex_PN0_positive_case
#print axioms ATK.HodgePointCycle.SpecComplex_PN0_all_H0
