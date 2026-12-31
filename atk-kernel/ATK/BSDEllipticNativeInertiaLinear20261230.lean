import ATK.BSDEllipticFiniteFieldInertia20261230
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.NumberTheory.NumberField.Basic
open Classical NumberField WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain
open scoped Pointwise
namespace ATK.BSDEllipticNativeInertiaLinear
open ATK.BSDEllipticFiniteFieldInertia
open ATK.BSDEllipticValuationComplement ATK.BSDEllipticReductionCollision
variable {L : Type*} [Field L] [NumberField L]

/-- Native ideal inertia on the integer ring implies residue-triviality on
the entire localized valuation ring, without any extension to a completion
or to an algebraic closure. -/
theorem native_inertia_residue_small (P : HeightOneSpectrum (𝓞 L))
    (σ : L ≃ₐ[ℚ] L)
    (hσ : galRestrict ℤ ℚ L (𝓞 L) σ ∈ P.asIdeal.inertia ((𝓞 L) ≃ₐ[ℤ] (𝓞 L)))
    (x : L) (hx : P.valuation L x≤1) :
    P.valuation L (σ x-x)<1 := by
  let v := P.valuation L
  let τ := galRestrict ℤ ℚ L (𝓞 L) σ
  obtain ⟨a,b,h⟩ := P.exists_primeCompl_mul_eq_of_integer x hx
  let b0 : 𝓞 L := b.val
  have hb : b0∉P.asIdeal := b.property
  have haI : τ a-a∈P.asIdeal := Ideal.mem_inertia.mp hσ a
  have hbI : τ b0-b0∈P.asIdeal := Ideal.mem_inertia.mp hσ b0
  have hτb : τ b0∉P.asIdeal := by
    intro he
    apply hb
    have hh := P.asIdeal.sub_mem he hbI
    simpa using hh
  have hvalb : v (algebraMap (𝓞 L) L b0)=1 :=
    P.valuation_eq_one_iff_notMem.mpr hb
  have hvalτb : v (algebraMap (𝓞 L) L (τ b0))=1 :=
    P.valuation_eq_one_iff_notMem.mpr hτb
  have hs := congrArg σ h
  rw [map_mul,←algebraMap_galRestrict_apply ℤ σ b0,
    ←algebraMap_galRestrict_apply ℤ σ a] at hs
  have hnum : τ a*b0-a*τ b0∈P.asIdeal := by
    rw [show τ a*b0-a*τ b0=(τ a-a)*b0-a*(τ b0-b0) by ring]
    exact P.asIdeal.sub_mem (P.asIdeal.mul_mem_right _ haI) (P.asIdeal.mul_mem_left _ hbI)
  have hmult : (σ x-x)*(algebraMap (𝓞 L) L b0*algebraMap (𝓞 L) L (τ b0)) =
      algebraMap (𝓞 L) L (τ a*b0-a*τ b0) := by
    rw [map_sub,map_mul,map_mul]
    change x * (algebraMap (𝓞 L) L b0) = algebraMap (𝓞 L) L a at h
    change σ x * (algebraMap (𝓞 L) L (τ b0))=algebraMap (𝓞 L) L (τ a) at hs
    linear_combination (algebraMap (𝓞 L) L b0)*hs -
      (algebraMap (𝓞 L) L (τ b0))*h
  have hh := (P.valuation_lt_one_iff_mem (K:=L) (τ a*b0-a*τ b0)).mpr hnum
  change v (algebraMap (𝓞 L) L (τ a*b0-a*τ b0))<1 at hh
  rw [←hmult,map_mul,map_mul,hvalb,hvalτb,mul_one,mul_one] at hh
  exact hh

/-- Inertia acts trivially on prime-to-residue torsion defined over the
original number field. Only geometric linear torsion is in scope. -/
theorem native_inertia_fixes_torsion (P : HeightOneSpectrum (𝓞 L))
    (E : WeierstrassCurve ℚ) (σ : L ≃ₐ[ℚ] L)
    (hσ : galRestrict ℤ ℚ L (𝓞 L) σ ∈ P.asIdeal.inertia ((𝓞 L) ≃ₐ[ℤ] (𝓞 L)))
    (hW : IntegralCoefficients (P.valuation L) (E⁄L))
    (hD : P.valuation L ((E⁄L).Δ)=1)
    (n : ℕ) (hn : n≠0) (hu : IsUnit (n:(P.valuation L).valuationSubring))
    (Q : (E⁄L).Point) (hQ : n • Q=0) : Point.map σ.toAlgHom Q=Q := by
  let v := P.valuation L
  let W := E⁄L
  let E0 : WeierstrassCurve v.valuationSubring :=
    ⟨⟨W.a₁,hW.a1⟩,⟨W.a₂,hW.a2⟩,⟨W.a₃,hW.a3⟩,⟨W.a₄,hW.a4⟩,⟨W.a₆,hW.a6⟩⟩
  have hD0 : v (E0.Δ : L)=1 := by
    change v (v.valuationSubring.subtype E0.Δ)=1
    rw [←WeierstrassCurve.map_Δ E0 v.valuationSubring.subtype]
    exact hD
  letI : (E0.map (algebraMap v.valuationSubring L)).IsElliptic := by
    constructor
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    change (E⁄L).Δ=0 at hzero
    rw [hzero,map_zero] at hD
    exact zero_ne_one hD
  have hσQ : n • Point.map σ.toAlgHom Q=0 := by rw [←map_nsmul,hQ,map_zero]
  have ht : n • (Point.map σ.toAlgHom Q-Q)=0 := by rw [nsmul_sub,hσQ,hQ,sub_self]
  cases Q with
  | zero => rfl
  | some x y h =>
    rw [Point.map_some] at ht hσQ ⊢
    let h' : W.Nonsingular (σ x) (σ y) :=
      ((E.toAffine.baseChange_nonsingular (f:=σ.toAlgHom) σ.injective _ _).mpr h)
    change Point.some (σ x) (σ y) h' = Point.some x y h
    change n • (Point.some (σ x) (σ y) h' - Point.some x y h)=0 at ht
    have hxy := prime_to_residue_torsion_integral_pair_any v E0 n hn hu x y h hQ
    have hσxy := prime_to_residue_torsion_integral_pair_any v E0 n hn hu (σ x) (σ y) h' hσQ
    let x0 : v.valuationSubring := ⟨x,hxy.1⟩
    let y0 : v.valuationSubring := ⟨y,hxy.2⟩
    let x1 : v.valuationSubring := ⟨σ x,hσxy.1⟩
    let y1 : v.valuationSubring := ⟨σ y,hσxy.2⟩
    have hxr := (residue_eq_iff_difference_small v x1 x0).2 (native_inertia_residue_small P σ hσ x hxy.1)
    have hyr := (residue_eq_iff_difference_small v y1 y0).2 (native_inertia_residue_small P σ hσ y hxy.2)
    exact integral_collision_torsion_injective_any v (E:=E0) hD0 n hn hu
      (x₁:=x1) (x₂:=x0) (y₁:=y1) (y₂:=y0) h' h hxr hyr ht

/-- The normalized adic valuation itself (not merely its valuation ring) is
fixed by native ideal inertia. Multiplicity of the fixed prime in principal
ideals is preserved by the ring automorphism. -/
theorem native_inertia_valuation_eq (P : HeightOneSpectrum (𝓞 L))
    (σ : L ≃ₐ[ℚ] L)
    (hσ : galRestrict ℤ ℚ L (𝓞 L) σ ∈ P.asIdeal.inertia ((𝓞 L) ≃ₐ[ℤ] (𝓞 L)))
    (x : L) : P.valuation L (σ x)=P.valuation L x := by
  let τ := galRestrict ℤ ℚ L (𝓞 L) σ
  have hstable : P.asIdeal.map τ.toRingHom=P.asIdeal := by
    have hstab := Ideal.inertia_le_stabilizer P.asIdeal hσ
    change τ • P.asIdeal=P.asIdeal at hstab
    exact hstab
  have hvint (a : 𝓞 L) : P.intValuation (τ a)=P.intValuation a := by
    by_cases ha : a=0
    · simp [ha]
    have hτa : τ a≠0 := fun hh => ha (τ.injective (hh.trans τ.map_zero.symm))
    rw [P.intValuation_eq_exp_neg_multiplicity hτa,P.intValuation_eq_exp_neg_multiplicity ha]
    have hm : emultiplicity P.asIdeal (Ideal.span {τ a}) =
        emultiplicity P.asIdeal (Ideal.span {a}) := by
      rw [emultiplicity_eq_emultiplicity_iff]
      intro m
      rw [Ideal.dvd_iff_le,Ideal.dvd_iff_le]
      have hpow : (P.asIdeal^m).map τ.toRingHom=P.asIdeal^m := by rw [Ideal.map_pow,hstable]
      have hspan : (Ideal.span {a}).map τ.toRingHom=Ideal.span {τ a} := by
        rw [Ideal.map_span]
        simp
      calc
        Ideal.span {τ a} ≤ P.asIdeal^m ↔
          (Ideal.span {a}).map τ.toRingHom ≤ (P.asIdeal^m).map τ.toRingHom := by rw [hspan,hpow]
        _ ↔ Ideal.span {a} ≤ P.asIdeal^m :=
          τ.toRingEquiv.idealComapOrderIso.symm.le_iff_le
    rw [multiplicity_eq_of_emultiplicity_eq hm]
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 L) x
  rw [map_div₀,←algebraMap_galRestrict_apply ℤ σ a,←algebraMap_galRestrict_apply ℤ σ b,
    map_div₀,map_div₀]
  simp only [P.valuation_of_algebraMap]
  change P.intValuation (τ a) / P.intValuation (τ b)=P.intValuation a / P.intValuation b
  rw [hvint,hvint]

set_option pp.fullNames true
#print axioms native_inertia_valuation_eq
#print axioms native_inertia_residue_small
#print axioms native_inertia_fixes_torsion
end ATK.BSDEllipticNativeInertiaLinear
