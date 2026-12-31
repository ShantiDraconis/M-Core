import ATK.BSDEllipticAffineLinearDescent20261230
import ATK.BSDEllipticFiniteBadPlaces20261230
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.RamificationInertia.Unramified
open Classical Field NumberField WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
namespace ATK.BSDEllipticGlobalGoodModel
open ATK.BSDEllipticValuationComplement ATK.BSDEllipticFiniteBadPlaces
variable {L : Type*} [Field L] [NumberField L]

/-- Explicit finite exclusion set and native lying-over valuation identity
supply good reduction and a valuation-unit multiplier in every finite field
above the good rational place, without any completion. -/
theorem good_model_at_global_prime
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : n≠0)
    (p : HeightOneSpectrum (𝓞 ℚ)) (P : HeightOneSpectrum (𝓞 L))
    [P.asIdeal.LiesOver p.asIdeal] (hp : p∉badPlaces E n) :
    IntegralCoefficients (P.valuation L) (E⁄L) ∧
      P.valuation L ((E⁄L).Δ)=1 ∧ IsUnit (n:(P.valuation L).valuationSubring) := by
  simp only [badPlaces,Set.mem_union,not_or,Support,Set.mem_setOf_eq,not_lt] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h6⟩,hD⟩,hDi⟩,hni⟩
  have hvD : p.valuation ℚ E.Δ=1 := by
    apply le_antisymm hD
    rw [map_inv₀] at hDi
    rcases inv_le_one_iff₀.mp hDi with h|h
    · exact ((by simpa using E.isUnit_Δ.ne_zero : p.valuation ℚ E.Δ≠0)
        (le_antisymm h zero_le)).elim
    · exact h
  have hvn : p.valuation ℚ (n:ℚ)=1 := by
    apply le_antisymm
    · simpa using p.valuation_le_one (K:=ℚ) (n : 𝓞 ℚ)
    · rw [map_inv₀] at hni
      rcases inv_le_one_iff₀.mp hni with h|h
      · exact ((by simpa [hn] : p.valuation ℚ (n:ℚ)≠0)
          (le_antisymm h zero_le)).elim
      · exact h
  have hle (a : ℚ) (ha : p.valuation ℚ a≤1) : P.valuation L (algebraMap ℚ L a)≤1 := by
    rw [←p.valuation_liesOver L P]
    exact pow_le_one₀ zero_le ha
  have heq (a : ℚ) (ha : p.valuation ℚ a=1) : P.valuation L (algebraMap ℚ L a)=1 := by
    rw [←p.valuation_liesOver L P,ha,one_pow]
  refine ⟨⟨hle E.a₁ h1,hle E.a₂ h2,hle E.a₃ h3,hle E.a₄ h4,hle E.a₆ h6⟩,?_,?_⟩
  · rw [WeierstrassCurve.baseChange,map_Δ]
    exact heq E.Δ hvD
  · apply (Valuation.valuationSubring.integers (P.valuation L)).isUnit_iff_valuation_eq_one.mpr
    change P.valuation L (n:L)=1
    rw [←map_natCast (algebraMap ℚ L)]
    exact heq (n:ℚ) hvn

open ATK.BSDRefinada ATK.BSDEllipticSelmerAffineRepresentation
open ATK.BSDEllipticAffineField ATK.BSDEllipticAffineLinearDescent

theorem zero_cocycle_torsion (E : WeierstrassCurve ℚ) (n : ℕ) :
    ∀ σ : absoluteGaloisGroup ℚ, n • ((0 : cociclos E) : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ=0 :=
  fun σ => by change n • (0 : PontosBar E ℚ)=0; simp

/-- The field of the zero affine cocycle is the geometric torsion field.
At every good prime its actual native inertia group is trivial. -/
theorem torsion_field_inertia_trivial (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) :
    let L := affineField E n hn 0 (zero_cocycle_torsion E n)
    letI : NumberField L := @NumberField.mk _ _ inferInstance (affineField_finite E n hn 0 (zero_cocycle_torsion E n))
    letI : IsGalois ℚ L := affineField_galois E n hn 0 (zero_cocycle_torsion E n)
    ∀ (p : HeightOneSpectrum (𝓞 ℚ)) (P : HeightOneSpectrum (𝓞 L))
      [P.asIdeal.LiesOver p.asIdeal], p∉badPlaces E n →
      P.asIdeal.inertia ((𝓞 L) ≃ₐ[ℤ] (𝓞 L))=⊥ := by
  dsimp only
  let g : cociclos E := 0
  let hg := zero_cocycle_torsion E n
  let L := affineField E n hn g hg
  letI : NumberField L := @NumberField.mk _ _ inferInstance (affineField_finite E n hn g hg)
  letI : IsGalois ℚ L := affineField_galois E n hn g hg
  intro p P hP hp
  change P.asIdeal.inertia ((𝓞 L) ≃ₐ[ℤ] (𝓞 L))=⊥
  obtain ⟨hW,hD,hu⟩ := good_model_at_global_prime E n (Nat.ne_of_gt hn) p P hp
  apply le_antisymm _ bot_le
  intro τ hτ
  let σL := (galRestrict ℤ ℚ L (𝓞 L)).symm τ
  obtain ⟨σ,hσ⟩ := AlgEquiv.restrictNormalHom_surjective (K₁:=L) (AlgebraicClosure ℚ) σL
  have hgal : galRestrict ℤ ℚ L (𝓞 L) (AlgEquiv.restrictNormalHom L σ)=τ := by
    rw [hσ]
    exact (galRestrict ℤ ℚ L (𝓞 L)).apply_symm_apply τ
  have hright := native_inertia_kills_affine_linear E n hn g hg σ P
    (by rwa [hgal]) hW hD hu
  have hrep : affineRepresentation E n g hg σ=1 := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      rfl
    · exact hright
  have hmem : σ∈(affineRepresentation E n g hg).ker := MonoidHom.mem_ker.mpr hrep
  have hker : (AlgEquiv.restrictNormalHom L).ker=(affineRepresentation E n g hg).ker := by
    rw [L.restrictNormalHom_ker]
    exact affineField_fixingSubgroup E n hn g hg
  have hσone : AlgEquiv.restrictNormalHom L σ=1 := MonoidHom.mem_ker.mp (hker.symm ▸ hmem)
  rw [←hgal,hσone,map_one]
  exact Subgroup.one_mem _

/-- Trivial native inertia gives index one in the original integer extension,
rather than a formal assertion about a local closure. -/
theorem torsion_field_ramificationIndex_one (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) :
    let L := affineField E n hn 0 (zero_cocycle_torsion E n)
    letI : NumberField L := @NumberField.mk _ _ inferInstance (affineField_finite E n hn 0 (zero_cocycle_torsion E n))
    letI : IsGalois ℚ L := affineField_galois E n hn 0 (zero_cocycle_torsion E n)
    ∀ (p : HeightOneSpectrum (𝓞 ℚ)) (P : HeightOneSpectrum (𝓞 L))
      [P.asIdeal.LiesOver p.asIdeal] (q : Ideal ℤ) [q.IsPrime] [P.asIdeal.LiesOver q]
      [PerfectField q.ResidueField], p∉badPlaces E n →
      P.asIdeal.ramificationIdx ℤ=1 := by
  dsimp only
  let L := affineField E n hn 0 (zero_cocycle_torsion E n)
  letI : NumberField L := @NumberField.mk _ _ inferInstance (affineField_finite E n hn 0 (zero_cocycle_torsion E n))
  letI : IsGalois ℚ L := affineField_galois E n hn 0 (zero_cocycle_torsion E n)
  intro p P hP q hq hPQ hperf hp
  have htriv := torsion_field_inertia_trivial E n hn p P hp
  letI : MulSemiringAction Gal(L/ℚ) (𝓞 L) := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  letI : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  have e : P.asIdeal.inertia Gal(L/ℚ) ≃*
      P.asIdeal.inertia ((𝓞 L) ≃ₐ[ℤ] (𝓞 L)) :=
    Ideal.inertiaEquiv _ (galRestrict ℤ ℚ L (𝓞 L)) (fun _ _ => rfl)
  have hc : Nat.card (P.asIdeal.inertia Gal(L/ℚ))=1 := by
    rw [Nat.card_congr e.toEquiv,htriv]
    simp
  rw [Ideal.card_inertia_eq_ramificationIdxIn q P.asIdeal] at hc
  rwa [Ideal.ramificationIdxIn_eq_ramificationIdx q P.asIdeal Gal(L/ℚ)] at hc

theorem rational_prime_generator_of_under_eq (p : HeightOneSpectrum (𝓞 ℚ)) (r : ℕ)
    (h : p.asIdeal.under ℤ=Ideal.span {(r:ℤ)}) :
    Rat.HeightOneSpectrum.natGenerator p=r := by
  have hspan : Ideal.span {(Rat.HeightOneSpectrum.natGenerator p:ℤ)}=Ideal.span {(r:ℤ)} := by
    rw [Rat.HeightOneSpectrum.span_natGenerator,←h,Ideal.under_def]
    have hf : algebraMap ℤ (𝓞 ℚ)=(Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom := Subsingleton.elim _ _
    rw [hf]
    change Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) p.asIdeal = Ideal.comap (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm p.asIdeal
    rw [Ideal.comap_symm]
  have ha := Ideal.span_singleton_eq_span_singleton.mp hspan
  exact_mod_cast (Int.associated_iff_natAbs.mp ha)

/-- The explicit finite rational prime set contains all ramification of the
actual n-torsion field. This is the zero-cocycle case only; it does not
declare the translation part of arbitrary Selmer classes unramified. -/
theorem torsion_field_unramified (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) :
    let L := affineField E n hn 0 (zero_cocycle_torsion E n)
    letI : NumberField L := @NumberField.mk _ _ inferInstance (affineField_finite E n hn 0 (zero_cocycle_torsion E n))
    letI : IsGalois ℚ L := affineField_galois E n hn 0 (zero_cocycle_torsion E n)
    ∀ r : ℕ, r.Prime → r∉badRationalPrimes E n →
      Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(r:ℤ)}) := by
  dsimp only
  let L := affineField E n hn 0 (zero_cocycle_torsion E n)
  letI : NumberField L := @NumberField.mk _ _ inferInstance (affineField_finite E n hn 0 (zero_cocycle_torsion E n))
  letI : IsGalois ℚ L := affineField_galois E n hn 0 (zero_cocycle_torsion E n)
  intro r hr hbad
  let q : Ideal ℤ := Ideal.span {(r:ℤ)}
  change Algebra.IsUnramifiedIn (𝓞 L) q
  have hqne : q≠⊥ := by simp [q,hr.ne_zero]
  haveI : q.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hr)
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro J hJ hJq
  have hJne : J≠⊥ := by
    intro he
    apply hqne
    rw [J.over_def q,he,Ideal.under_bot]
  let P : HeightOneSpectrum (𝓞 L) := ⟨J,hJ,hJne⟩
  let p : HeightOneSpectrum (𝓞 ℚ) := P.under (𝓞 ℚ)
  letI : P.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hq' : p.asIdeal.under ℤ=q := by
    change (J.under (𝓞 ℚ)).under ℤ=q
    rw [Ideal.under_under,←J.over_def q]
  have hnat : Rat.HeightOneSpectrum.natGenerator p=r :=
    rational_prime_generator_of_under_eq p r hq'
  have hp : p∉badPlaces E n := by
    intro hh
    apply hbad
    rw [badRationalPrimes,Set.Finite.mem_toFinset]
    exact ⟨p,hh,hnat⟩
  letI : P.asIdeal.LiesOver q := hJq
  exact torsion_field_ramificationIndex_one E n hn p P q hp

set_option pp.fullNames true
#print axioms good_model_at_global_prime
#print axioms torsion_field_inertia_trivial
#print axioms torsion_field_ramificationIndex_one
#print axioms rational_prime_generator_of_under_eq
#print axioms torsion_field_unramified
end ATK.BSDEllipticGlobalGoodModel
