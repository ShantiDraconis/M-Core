import ATK.BSDPointSmoothEquiv
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

namespace ATK.BSDE32CompletionBridge
open IsDedekindDomain HeightOneSpectrum NumberField WeierstrassCurve WeierstrassCurve.Affine
open ATK.BSDE32OddReduction

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
noncomputable section
local instance : DecidableEq ℚ_[2] := Classical.decEq _
local instance : DecidableEq (placeTwo.adicCompletion ℚ) := Classical.decEq _

abbrev K₂ := placeTwo.adicCompletion ℚ
abbrev R₂ := placeTwo.adicCompletionIntegers ℚ

private def p₂ : Nat.Primes := ⟨2,Nat.prime_two⟩

def fieldEquiv : ℚ_[2] ≃ₐ[ℚ] K₂ :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) p₂).toAlgEquiv

def integerEquiv : ℤ_[2] ≃ₐ[ℤ] R₂ :=
  (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p₂).toAlgEquiv

theorem field_integer_compatibility (x : ℤ_[2]) :
    fieldEquiv (algebraMap ℤ_[2] ℚ_[2] x) =
      algebraMap R₂ K₂ (integerEquiv x) := by
  exact (PadicInt.coe_adicCompletionIntegersEquiv_apply (𝓞 ℚ) p₂ x).symm

theorem field_integer_compatibility_symm (x : R₂) :
    fieldEquiv.symm (algebraMap R₂ K₂ x) =
      algebraMap ℤ_[2] ℚ_[2] (integerEquiv.symm x) := by
  apply fieldEquiv.injective
  rw [AlgEquiv.apply_symm_apply, field_integer_compatibility, AlgEquiv.apply_symm_apply]

private abbrev E := ATK.L4Base.E32.toAffine

private theorem point_map_surjective :
    Function.Surjective (Point.map (W' := E) fieldEquiv.toAlgHom) := by
  intro P
  refine ⟨Point.map (W' := E) fieldEquiv.symm.toAlgHom P, ?_⟩
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [Point.map_some, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]

def basePointEquiv :
    (E.baseChange ℚ_[2]).Point ≃+ (E.baseChange K₂).Point :=
  { Equiv.ofBijective (Point.map (W' := E) fieldEquiv.toAlgHom)
      ⟨Point.map_injective _, point_map_surjective⟩ with
    map_add' := (Point.map (W' := E) fieldEquiv.toAlgHom).map_add }

theorem basePointEquiv_zero : basePointEquiv 0 = 0 := rfl

open IsDiscreteValuationRing IsLocalRing
private abbrev WK := ATK.L4Base.E32.baseChange K₂
private abbrev WP := ATK.L4Base.E32.baseChange ℚ_[2]

private theorem algebra_square :
    fieldEquiv.symm.toRingHom.comp (algebraMap R₂ K₂) =
      (algebraMap ℤ_[2] ℚ_[2]).comp integerEquiv.symm.toRingHom :=
  RingHom.ext field_integer_compatibility_symm

private theorem integral_map_back (V : WeierstrassCurve K₂) [IsIntegral R₂ V] :
    IsIntegral ℤ_[2] (V.map fieldEquiv.symm.toRingHom) := by
  obtain ⟨V₀,h₀⟩ := (inferInstance : IsIntegral R₂ V).integral
  refine ⟨⟨V₀.map integerEquiv.symm.toRingHom, ?_⟩⟩
  rw [h₀, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, map_map, map_map,
    algebra_square]

private theorem mapped_WK : WK.map fieldEquiv.symm.toRingHom = WP := by
  exact WeierstrassCurve.map_baseChange ATK.L4Base.E32 fieldEquiv.symm.toAlgHom

private theorem integral_WK : IsIntegral R₂ WK := by
  refine ⟨⟨⟨0,0,0,-1,0⟩, ?_⟩⟩
  ext <;> simp [WK, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]

private theorem WP_discriminant : WP.Δ = (2 : ℚ_[2])^6 := by
  change (ATK.L4Base.E32.baseChange ℚ_[2]).Δ = _
  rw [WeierstrassCurve.baseChange, map_Δ]
  norm_num [ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem minimal_in_number_field_completion : IsMinimal R₂ WK := by
  let _ := integral_WK
  refine ⟨⟨by simpa only [one_smul] using integral_WK, ?_⟩⟩
  intro C hi _
  let _ := hi
  let D := C.map fieldEquiv.symm.toRingHom
  have hD : IsIntegral ℤ_[2] (D • WP) := by
    rw [← mapped_WK, map_variableChange]
    exact integral_map_back (C • WK)
  let _ := hD
  have hd := ATK.BSDMinimalModelTransport.no_smaller_E32_discriminant D
  have hp : (2 : ℚ_[2]).valuation = 1 := by
    have h := Padic.valuation_p (p := 2)
    norm_num at h ⊢
  rw [variableChange_Δ, WP_discriminant,
    Padic.valuation_mul (pow_ne_zero _ (Units.ne_zero D.u⁻¹)) (pow_ne_zero _ (by norm_num)),
    Padic.valuation_pow, Padic.valuation_pow, hp] at hd
  have hv : 0 ≤ (↑D.u⁻¹ : ℚ_[2]).valuation := by rw [Units.val_inv_eq_inv_val, Padic.valuation_inv]; norm_num at hd; omega
  let r := Padic.lift (↑D.u⁻¹ : ℚ_[2]) ((Padic.norm_le_one_iff_val_nonneg _).mpr hv)
  have hmap : algebraMap R₂ K₂ (integerEquiv r) = (↑C.u⁻¹ : K₂) := by
    rw [← field_integer_compatibility, PadicInt.algebraMap_apply, PadicInt.coe_lift]
    change fieldEquiv (fieldEquiv.symm (↑C.u⁻¹ : K₂)) = _
    exact fieldEquiv.apply_symm_apply _
  have hle : (valuation K₂ (maximalIdeal R₂)) (↑C.u⁻¹ : K₂) ≤ 1 := by
    rw [← hmap]
    exact valuation_le_one (maximalIdeal R₂) _
  change (valuation_Δ_aux R₂ (C • WK)).val ≤ (valuation_Δ_aux R₂ ((1 : VariableChange K₂) • WK)).val
  rw [one_smul, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ, map_mul, map_pow]
  exact mul_le_of_le_one_left' (pow_le_one₀ (by exact zero_le) hle)


local instance : IsMinimal R₂ WK := minimal_in_number_field_completion
local instance : IsMinimal ℤ_[2] WP := ATK.BSDMinimalModelTransport.E32_isMinimal_at_two

private def explicitIntegral (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0,0,0,-1,0⟩

private theorem explicit_integral_eq (R K : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra ℚ K] [Algebra R K] [IsFractionRing R K]
    [IsIntegral R (ATK.L4Base.E32.baseChange K)] :
    integralModel R (ATK.L4Base.E32.baseChange K) = explicitIntegral R := by
  apply WeierstrassCurve.ext <;> apply IsFractionRing.injective R K
  · rw [integralModel_a₁_eq]; simp [explicitIntegral, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]
  · rw [integralModel_a₂_eq]; simp [explicitIntegral, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]
  · rw [integralModel_a₃_eq]; simp [explicitIntegral, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]
  · rw [integralModel_a₄_eq]; simp [explicitIntegral, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]
  · rw [integralModel_a₆_eq]; simp [explicitIntegral, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]

private theorem residue_compatibility (a b : ℤ_[2]) :
    (WK.reduction R₂).toAffine.Nonsingular (residue R₂ (integerEquiv a))
      (residue R₂ (integerEquiv b)) ↔
    (WP.reduction ℤ_[2]).toAffine.Nonsingular (residue ℤ_[2] a) (residue ℤ_[2] b) := by
  let f := ResidueField.mapEquiv integerEquiv.toRingEquiv
  have he : (WP.reduction ℤ_[2]).map f.toRingHom = WK.reduction R₂ := by
    unfold reduction
    rw [explicit_integral_eq ℤ_[2] ℚ_[2], explicit_integral_eq R₂ K₂]
    ext <;> simp [explicitIntegral]
  have hh := (WP.reduction ℤ_[2]).toAffine.map_nonsingular (f := f.toRingHom) f.injective
    (residue ℤ_[2] a) (residue ℤ_[2] b)
  change ((WP.reduction ℤ_[2]).map f.toRingHom).toAffine.Nonsingular
    (residue R₂ (integerEquiv a)) (residue R₂ (integerEquiv b)) ↔ _ at hh
  rwa [he] at hh

open ATK.BSDE32SmoothSet

private theorem mem_smooth_some
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (V : WeierstrassCurve K) [IsMinimal R V]
    {x y : K} (h : V.toAffine.Nonsingular x y) :
    Point.some x y h ∈ smoothAtMinimal R K V ↔
      ∀ a b : R, algebraMap R K a = x → algebraMap R K b = y →
        (V.reduction R).toAffine.Nonsingular (residue R a) (residue R b) := by
  constructor
  · intro H
    exact H x y h rfl
  · intro H q r h' he a b ha hb
    obtain ⟨rfl,rfl⟩ := Point.some.inj he
    exact H a b ha hb

theorem basePointEquiv_mem_smooth (P : WP.toAffine.Point) :
    basePointEquiv P ∈ smoothAtMinimal R₂ K₂ WK ↔
      P ∈ smoothAtMinimal ℤ_[2] ℚ_[2] WP := by
  cases P with
  | zero =>
    have h0 (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        [Field K] [Algebra R K] [IsFractionRing R K]
        (V : WeierstrassCurve K) [IsMinimal R V] :
        (0 : V.toAffine.Point) ∈ smoothAtMinimal R K V := by
      intro x y h he
      exact (Point.some_ne_zero h he.symm).elim
    exact iff_of_true (h0 R₂ K₂ WK) (h0 ℤ_[2] ℚ_[2] WP)
  | some x y hp =>
    change (Point.map (W' := E) fieldEquiv.toAlgHom (Point.some x y hp)) ∈ _ ↔ _
    rw [Point.map_some, mem_smooth_some, mem_smooth_some]
    constructor
    · intro h a b ha hb
      apply (residue_compatibility a b).mp
      apply h
      · rw [← field_integer_compatibility,ha]; rfl
      · rw [← field_integer_compatibility,hb]; rfl
    · intro h a b ha hb
      obtain ⟨a,rfl⟩ := integerEquiv.surjective a
      obtain ⟨b,rfl⟩ := integerEquiv.surjective b
      apply (residue_compatibility a b).mpr
      apply h
      · apply fieldEquiv.injective
        rwa [field_integer_compatibility]
      · apply fieldEquiv.injective
        rwa [field_integer_compatibility]

set_option maxHeartbeats 1200000 in
theorem tamagawa_E32 : ATK.BSDRefinada.tamagawa ATK.L4Base.E32 = 2 := by
  let C := (WK.exists_isMinimal R₂).choose
  have he : C • WK = WK.minimal R₂ := rfl
  let _ : IsMinimal R₂ (C • WK) := he.symm ▸ inferInstanceAs (IsMinimal R₂ (WK.minimal R₂))
  have hn : WK.Δ ≠ 0 := by
    intro hz
    have hd := congrArg WeierstrassCurve.Δ mapped_WK
    rw [map_Δ,hz,map_zero,WP_discriminant] at hd
    exact (pow_ne_zero 6 (show (2 : ℚ_[2]) ≠ 0 by norm_num)) hd.symm
  let e := ATK.BSDPointChangeEquiv.pointAddEquiv WK C
  let full := basePointEquiv.trans e.symm
  apply tamagawa_E32_of_smooth_addEquiv full
  ext q
  constructor
  · rintro ⟨P,hs,rfl⟩
    apply (ATK.BSDPointSmoothEquiv.pointMap_mem_smooth_iff R₂ K₂ WK C hn _).mp
    change e (e.symm (basePointEquiv P)) ∈ smoothAtMinimal R₂ K₂ WK
    rw [AddEquiv.apply_symm_apply]
    exact (basePointEquiv_mem_smooth P).mpr hs
  · intro hq
    obtain ⟨P,eP⟩ := basePointEquiv.surjective (e q)
    refine ⟨P, ?_, ?_⟩
    · apply (basePointEquiv_mem_smooth P).mp
      rw [eP]
      exact (ATK.BSDPointSmoothEquiv.pointMap_mem_smooth_iff R₂ K₂ WK C hn q).mpr hq
    · change e.symm (basePointEquiv P) = q
      rw [eP]
      exact e.symm_apply_apply q


end
end ATK.BSDE32CompletionBridge

#print axioms ATK.BSDE32CompletionBridge.field_integer_compatibility
#print axioms ATK.BSDE32CompletionBridge.field_integer_compatibility_symm
#print axioms ATK.BSDE32CompletionBridge.basePointEquiv

#print axioms ATK.BSDE32CompletionBridge.minimal_in_number_field_completion

#print axioms ATK.BSDE32CompletionBridge.basePointEquiv_mem_smooth
#print axioms ATK.BSDE32CompletionBridge.tamagawa_E32
