import ATK.MathlibBridge.HodgePrincipalOpen
import ATK.MathlibBridge.HodgeAffinePoints

/-! The bijection for localization is a homeomorphism for the topology of
pointwise evaluation on complex algebra characters. -/
namespace ATK.MathlibBridge.HodgePrincipalOpen

open ATK.MathlibBridge.HodgeLocalization

noncomputable abbrev characterTopology (R : Type*) [CommRing R] [Algebra ℂ R] :
    TopologicalSpace (R →ₐ[ℂ] ℂ) :=
  TopologicalSpace.induced (fun f : R →ₐ[ℂ] ℂ => (f : R → ℂ)) inferInstance

attribute [local instance] characterTopology

theorem continuous_eval {R : Type*} [CommRing R] [Algebra ℂ R] (a : R) :
    Continuous (fun f : R →ₐ[ℂ] ℂ => f a) :=
  (continuous_apply a).comp continuous_induced_dom

theorem continuous_iff_eval {R Z : Type*} [CommRing R] [Algebra ℂ R]
    [TopologicalSpace Z] (F : Z → (R →ₐ[ℂ] ℂ)) :
    Continuous F ↔ ∀ a : R, Continuous (fun z => F z a) := by
  constructor
  · intro h a
    exact (continuous_eval a).comp h
  · intro h
    exact continuous_induced_rng.mpr (continuous_pi h)

variable {A S : Type*} [CommRing A] [CommRing S]
  [Algebra ℂ A] [Algebra ℂ S] [Algebra A S] [IsScalarTower ℂ A S]
  (g : A) [IsLocalization.Away g S]

theorem isOpen_nonvanishing : IsOpen {f : A →ₐ[ℂ] ℂ | f g ≠ 0} :=
  (isClosed_eq (continuous_eval g) continuous_const).isOpen_compl

theorem continuous_restrictPoint :
    Continuous (restrictPoint (S := S) g) := by
  apply Continuous.subtype_mk
  apply (continuous_iff_eval _).mpr
  intro a
  exact continuous_eval (algebraMap A S a)

theorem continuous_extendPoint :
    Continuous (fun f : {h : A →ₐ[ℂ] ℂ // h g ≠ 0} =>
      extendPoint (S := S) g f.val f.property) := by
  apply (continuous_iff_eval _).mpr
  intro s
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (Submonoid.powers g) s
  have hne (f : {h : A →ₐ[ℂ] ℂ // h g ≠ 0}) : f.val b.val ≠ 0 := by
    have hu := IsLocalization.map_units S b
    have hh := isUnit_iff_ne_zero.mp
      (IsUnit.map (extendPoint (S := S) g f.val f.property).toRingHom hu)
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, extendPoint_restrict] using hh
  have hid (f : {h : A →ₐ[ℂ] ℂ // h g ≠ 0}) :
      extendPoint (S := S) g f.val f.property s = f.val a / f.val b.val := by
    apply (eq_div_iff (hne f)).mpr
    have h := congrArg (extendPoint (S := S) g f.val f.property) hab
    simpa only [map_mul, extendPoint_restrict] using h
  simpa only [hid, Function.comp_def] using
    ((continuous_eval a).comp continuous_subtype_val).div₀
      ((continuous_eval b.val).comp continuous_subtype_val) hne

/-- Complex points of the localization at `g` are homeomorphic to the
open set of complex points at which `g` does not vanish. -/
noncomputable def pointHomeomorph :
    (S →ₐ[ℂ] ℂ) ≃ₜ {h : A →ₐ[ℂ] ℂ // h g ≠ 0} where
  toEquiv := pointEquiv g
  continuous_toFun := continuous_restrictPoint g
  continuous_invFun := continuous_extendPoint g

/-- The evaluation topology agrees with the previously defined topology of
the polynomial zero locus. -/
noncomputable def affinePointsHomeomorph {ι : Type*} (T : Set (MvPolynomial ι ℂ)) :
    HodgeAffine.Points T ≃ₜ (HodgeAffine.CoordRing T →ₐ[ℂ] ℂ) := by
  refine ⟨HodgeAffine.pointsEquivCharacters T, ?_, ?_⟩
  · apply (continuous_iff_eval _).mpr
    exact HodgeAffine.continuous_characterEval
  · apply (HodgeAffine.continuous_iff_characterEval _).mpr
    intro a
    change Continuous (fun f => (HodgeAffine.pointsEquivCharacters T)
      ((HodgeAffine.pointsEquivCharacters T).symm f) a)
    simpa only [Equiv.apply_symm_apply] using (continuous_eval a)

end ATK.MathlibBridge.HodgePrincipalOpen

#print axioms ATK.MathlibBridge.HodgePrincipalOpen.isOpen_nonvanishing
#print axioms ATK.MathlibBridge.HodgePrincipalOpen.pointHomeomorph

#print axioms ATK.MathlibBridge.HodgePrincipalOpen.affinePointsHomeomorph
