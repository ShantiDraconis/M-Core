import ATK.BSDShaPeriodSquareBounds20261231
import ATK.BSDEllipticSelmerUnconditional20261230
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! Keep the small, generally nonnormal splitting extension in the same
native ramification universe as the affine Selmer field. The local inertia
argument from the historical Selmer finiteness proof is replayed as its
own explicit producer; discriminant divisibility transports its arithmetic
support to the small field. -/
namespace ATK.BSDShaSmallSplittingArithmetic
open Classical Field NumberField WeierstrassCurve
open IsDedekindDomain HeightOneSpectrum
open ATK.BSDRefinada ATK.BSDShaSplittingField ATK.BSDShaPeriodSquareBounds
open ATK.BSDEllipticUniversalKummer ATK.BSDEllipticSelmerAffineRepresentation
open ATK.BSDEllipticSelmerQuotient ATK.BSDEllipticSelmerHermite ATK.BSDEllipticAffineField
open ATK.BSDEllipticSelmerCompletionConsumer ATK.BSDCompletionLiesOver
open ATK.BSDEllipticLocalSpectralValuation ATK.BSDEllipticNativeInertiaLinear
open ATK.BSDEllipticGlobalGoodModel ATK.BSDEllipticFiniteBadPlaces
open ATK.BSDInertiaUnramified ATK.BSDEllipticAbsoluteInertiaExtension
open scoped Valued NNReal

/-- The zero stabilizer contains the kernel of the full affine module
representation, so the canonical small field is a genuine subfield of the
original Selmer affine field. -/
theorem splittingField_le_selmerField (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) (z : selmerZ E n) :
    splittingField E z.val ≤ selmerField E n hn z := by
  have hker : (affineRepresentation E n z.val (selmerZ_torsion E n z)).ker ≤ zeroSubgroup E z.val := by
    intro σ hσ
    have he := congrArg SemidirectProduct.left (MonoidHom.mem_ker.mp hσ)
    have hz := congrArg (fun t : Multiplicative (TorsionPoint E n) => (Multiplicative.toAdd t).val) he
    exact hz
  unfold splittingField selmerField affineField affineClosedKernel
  exact IntermediateField.fixedField_le hker

/-- Extract the actual good-prime ramification producer from the already
certified local arithmetic, not merely its finite-Selmer consumer. -/
theorem actual_selmerField_unramified (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) (z : selmerZ E n) (r : ℕ) (hr : r.Prime)
    (hbad : r ∉ badRationalPrimes E n) :
    Algebra.IsUnramifiedIn (𝓞 (selmerField E n hn z)) (Ideal.span {(r:ℤ)}) := by
  let L := selmerField E n hn z
  letI : NumberField L := @NumberField.mk _ _ inferInstance (selmerField_finite E n hn z)
  letI : IsGalois ℚ L := affineField_galois E n hn z.val (selmerZ_torsion E n z)
  apply unramified_of_inertia_trivial L r hr
  intro J hJ hJq
  let q : Ideal ℤ := Ideal.span {(r:ℤ)}
  have hqne : q ≠ ⊥ := by simp [q,hr.ne_zero]
  haveI : q.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hr)
  have hJne : J ≠ ⊥ := by
    intro he
    apply hqne
    rw [J.over_def q,he,Ideal.under_bot]
  let P : HeightOneSpectrum (𝓞 L) := ⟨J,hJ,hJne⟩
  let p : HeightOneSpectrum (𝓞 ℚ) := P.under (𝓞 ℚ)
  letI : P.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hq' : p.asIdeal.under ℤ=q := by
    change (J.under (𝓞 ℚ)).under ℤ=q
    rw [Ideal.under_under,←J.over_def q]
  have hnat : Rat.HeightOneSpectrum.natGenerator p=r := rational_prime_generator_of_under_eq p r hq'
  have hp : p∉badPlaces E n := by
    intro hh
    apply hbad
    rw [badRationalPrimes,Set.Finite.mem_toFinset]
    exact ⟨p,hh,hnat⟩
  apply le_antisymm
  · intro τ ht
    let e := Ideal.inertiaEquiv P.asIdeal (galRestrict ℤ ℚ L (𝓞 L)) (fun a b => by
      apply IsFractionRing.injective (𝓞 L) L
      change algebraMap (𝓞 L) L (galRestrict ℤ ℚ L (𝓞 L) a b) = a (algebraMap (𝓞 L) L b)
      exact algebraMap_galRestrict_apply ℤ a b)
    have hτ : galRestrict ℤ ℚ L (𝓞 L) τ ∈ P.asIdeal.inertia ((𝓞 L) ≃ₐ[ℤ] (𝓞 L)) := (e ⟨τ,ht⟩).property
    have hv := native_inertia_valuation_eq P τ hτ
    have hres := native_inertia_residue_small P τ hτ
    letI : CharZero (p.adicCompletion ℚ) := charZero_of_injective_algebraMap (algebraMap ℚ (p.adicCompletion ℚ)).injective
    obtain ⟨σ,hσ,hσres⟩ := absolute_inertia_extension (p.adicCompletion ℚ)
      (completionRange p P) (rangeAut p P τ hv) (rangeAut_residue_small p P τ hv hres)
    have he := affine_aut_eq_one_of_local_extension E n hn z p hp P τ hv σ hσres
      (fun x => hσ (completionRangeEquiv p P x))
    exact Subgroup.mem_bot.mpr he
  · exact bot_le

noncomputable def smallDiscriminant (E : WeierstrassCurve ℚ) (f : cociclos E) : ℤ :=
  letI := splittingField_finite E f
  letI : NumberField (splittingField E f) := @NumberField.mk _ _ inferInstance (splittingField_finite E f)
  NumberField.discr (splittingField E f)

/-- Discriminant divisibility is exact and does not require the small field
to be Galois. -/
theorem smallField_discr_dvd_selmerField_discr (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) (z : selmerZ E n) :
    smallDiscriminant E z.val ∣ selmerDiscriminant E n hn z := by
  let K := splittingField E z.val
  let L := selmerField E n hn z
  letI : NumberField K := @NumberField.mk _ _ inferInstance (splittingField_finite E z.val)
  letI : NumberField L := @NumberField.mk _ _ inferInstance (selmerField_finite E n hn z)
  letI : Algebra K L := (IntermediateField.inclusion (splittingField_le_selmerField E n hn z)).toAlgebra
  change NumberField.discr K ∣ NumberField.discr L
  exact NumberField.discr_dvd_discr K L

/-- The small splitting field itself is unramified outside the actual finite
bad-prime support, by divisibility of discriminants. -/
theorem actual_smallField_unramified (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) (z : selmerZ E n) (r : ℕ) (hr : r.Prime)
    (hbad : r ∉ badRationalPrimes E n) :
    Algebra.IsUnramifiedIn (𝓞 (splittingField E z.val)) (Ideal.span {(r:ℤ)}) := by
  let K := splittingField E z.val
  let L := selmerField E n hn z
  letI : NumberField K := @NumberField.mk _ _ inferInstance (splittingField_finite E z.val)
  letI : NumberField L := @NumberField.mk _ _ inferInstance (selmerField_finite E n hn z)
  have hrz : Prime (r:ℤ) := Nat.prime_iff_prime_int.mp hr
  have hU := actual_selmerField_unramified E n hn z r hr hbad
  have hp : ¬ (r:ℤ) ∣ discr L := (NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) hrz).mpr hU
  apply (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hrz).mp
  intro hd
  have hdvd := smallField_discr_dvd_selmerField_discr E n hn z
  change discr K ∣ discr L at hdvd
  exact hp (hd.trans hdvd)

/-- This particular generally nonnormal field already has degree ≤ n²:
its cardinal counts distinct torsion-valued cocycle values, not the full
affine automorphism group. -/
theorem actual_smallField_degree_bound (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 0<n) (z : selmerZ E n) :
    Module.finrank ℚ (splittingField E z.val) ≤ n^2 := by
  letI : Finite (TorsionPoint E n) := pontosBar_n_torsion_finite E n hn
  let j : Set.range (z.val : absoluteGaloisGroup ℚ → PontosBar E ℚ) → TorsionPoint E n :=
    fun x => ⟨x.val, by obtain ⟨σ,hσ⟩ := x.property; rw [← hσ]; exact selmerZ_torsion E n z σ⟩
  have hj : Function.Injective j := fun x y h => Subtype.ext (congrArg (fun T : TorsionPoint E n => T.val) h)
  rw [splittingField_degree E z.val, ← actual_geometric_torsion_card_square E n hn]
  exact Nat.card_le_card_of_injective j hj

/-- Every actual Sha[n] class admits a genuinely small splitting extension
unramified outside the native bad-prime support. This is an arithmetic
producer with degree n², not the previous exponential affine-field bound. -/
theorem exists_actual_small_unramified_splitting_field (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (a : sha E) (n : ℕ) (hn : 0<n) (ha : n • a = 0) :
    ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (f : cociclos E),
      FiniteDimensional ℚ L ∧ Module.finrank ℚ L ≤ n^2 ∧
      QuotientAddGroup.mk' (cobordos E) f = a.val ∧
      (∀ σ ∈ L.fixingSubgroup, (f : absoluteGaloisGroup ℚ → PontosBar E ℚ) σ = 0) ∧
      ∀ r : ℕ, r.Prime → r ∉ badRationalPrimes E n →
        Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(r:ℤ)}) := by
  obtain ⟨g,hgsha,hgt,hclass⟩ := sha_n_lift E n hn a ha
  have hkill : n • g = 0 := by
    apply Subtype.ext
    funext σ
    exact hgt σ
  let z : selmerZ E n := ⟨g,⟨hgsha,hkill⟩⟩
  refine ⟨splittingField E g,g,splittingField_finite E g,actual_smallField_degree_bound E n hn z,hclass,?_,?_⟩
  · intro σ hσ
    rw [splittingField_fixingSubgroup] at hσ
    exact hσ
  · exact actual_smallField_unramified E n hn z

set_option pp.fullNames true
#print axioms splittingField_le_selmerField
#print axioms actual_selmerField_unramified
#print axioms smallField_discr_dvd_selmerField_discr
#print axioms actual_smallField_unramified
#print axioms actual_smallField_degree_bound
#print axioms exists_actual_small_unramified_splitting_field
end ATK.BSDShaSmallSplittingArithmetic
