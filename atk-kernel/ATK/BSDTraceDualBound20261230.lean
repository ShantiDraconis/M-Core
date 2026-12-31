
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Ideal.NatInt
open scoped nonZeroDivisors
open NumberField FractionalIdeal Module Algebra

namespace ATK.BSDTraceDualBound

/-- If x pairs integrally under trace with every integer of the extension,
then multiplication by a base uniformizer times the extension degree has
strictly positive valuation. This is a direct inverse test, not an
Eisenstein-polynomial argument. -/
theorem trace_dual_uniformizer_degree
    {K L Γ Δ : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Δ]
    (vK : Valuation K Γ) (vL : Valuation L Δ)
    (π : K) (hπ0 : π≠0) (hπ : vK π < 1)
    (hd : (Module.finrank K L:K) ≠ 0) (x : L)
    (hx : ∀ y : L, vL y ≤ 1 → vK (Algebra.trace K L (x*y)) ≤ 1) :
    vL (x * algebraMap K L (π*(Module.finrank K L:K))) < 1 := by
  by_contra! h
  let d := (Module.finrank K L : K)
  let c := π*d
  have hc : c ≠ 0 := mul_ne_zero hπ0 hd
  have hcL : algebraMap K L c ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr hc
  have hx0 : x≠0 := by
    intro hz
    simp [hz] at h
  let y := (x*algebraMap K L c)⁻¹
  have hy : vL y ≤ 1 := by
    change vL (x * algebraMap K L c)⁻¹ ≤ 1
    rw [map_inv₀]
    exact inv_le_one_iff₀.mpr (Or.inr h)
  have hxy : x*y=algebraMap K L c⁻¹ := by
    dsimp [y]
    rw [map_inv₀]
    field_simp
  have ht := hx y hy
  have htrace : Algebra.trace K L (x*y)=π⁻¹ := by
    rw [hxy,Algebra.trace_algebraMap,nsmul_eq_mul]
    change d * c⁻¹=π⁻¹
    unfold c
    have hd' : d≠0 := hd
    field_simp [hd']
  rw [htrace,map_inv₀] at ht
  have hp : vK π ≠ 0 := (vK.ne_zero_iff).mpr hπ0
  rcases inv_le_one_iff₀.mp ht with hz|hz
  · exact hp (le_antisymm hz zero_le)
  · exact (not_le_of_gt hπ) hz

/-- A rational scalar dividing the whole different ideal must divide the
degree of the number field. This exact global trace test requires no
monogenic ring of integers. -/
theorem integer_span_divides_different_imp_dvd_degree
    (L : Type*) [Field L] [NumberField L] (a : ℤ) (ha : a≠0)
    (h : differentIdeal ℤ (𝓞 L) ≤ Ideal.span {(a : 𝓞 L)}) :
    a ∣ (Module.finrank ℚ L:ℤ) := by
  let I : Ideal (𝓞 L) := Ideal.span {(a : 𝓞 L)}
  have hI : I≠⊥ := Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast ha)
  have ht := (differentialIdeal_le_iff (A:=ℤ) (K:=ℚ) (L:=L) hI).mp h
  have hx : ((a:L)⁻¹ : L) ∈ ((I : FractionalIdeal (𝓞 L)⁰ L)⁻¹ : FractionalIdeal (𝓞 L)⁰ L) := by
    dsimp [I]
    rw [FractionalIdeal.coeIdeal_span_singleton,FractionalIdeal.spanSingleton_inv]
    rw [map_intCast]
    exact FractionalIdeal.mem_spanSingleton_self (𝓞 L)⁰ ((a:L)⁻¹)
  have htrace : Algebra.trace ℚ L ((a:L)⁻¹) ∈ (1 : Submodule ℤ ℚ) :=
    ht ⟨(a:L)⁻¹,hx,rfl⟩
  rw [Submodule.one_eq_range] at htrace
  obtain ⟨b,hb⟩ := htrace
  have hr : Algebra.trace ℚ L ((a:L)⁻¹)=(Module.finrank ℚ L:ℚ)*(a:ℚ)⁻¹ := by
    rw [show ((a:L)⁻¹)=algebraMap ℚ L ((a:ℚ)⁻¹) by simp,Algebra.trace_algebraMap,nsmul_eq_mul]
  have h' : (b:ℚ)=(Module.finrank ℚ L:ℚ)*(a:ℚ)⁻¹ := hb.trans hr
  refine ⟨b,?_⟩
  have haQ : (a:ℚ)≠0 := by exact_mod_cast ha
  have he : (Module.finrank ℚ L:ℚ) = (a:ℚ)*(b:ℚ) := by
    rw [h']
    field_simp
  exact_mod_cast he

#print axioms trace_dual_uniformizer_degree
#print axioms integer_span_divides_different_imp_dvd_degree

/-- Integral elements of the number field remain integral under every
automorphism, and the trace-dual of its integral lattice is stable. -/
theorem one_fractional_stable (L : Type*) [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) {x : L}
    (hx : x∈(1 : FractionalIdeal (𝓞 L)⁰ L)) :
    σ x ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := by
  obtain ⟨b,hb⟩ := (FractionalIdeal.mem_one_iff (𝓞 L)⁰).mp hx
  refine (FractionalIdeal.mem_one_iff (𝓞 L)⁰).mpr ⟨RingOfIntegers.mapRingEquiv σ.toRingEquiv b,?_⟩
  rw [←hb]
  rfl

theorem codifferent_stable (L : Type*) [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) {x : L}
    (hx : x ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 L)⁰ L)) :
    σ x ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 L)⁰ L) := by
  rw [mem_dual (by simp)] at hx ⊢
  intro y hy
  have h := hx (σ.symm y) (one_fractional_stable L σ.symm hy)
  rw [traceForm_apply] at h ⊢
  have he : σ x*y = σ (x*σ.symm y) := by rw [map_mul,σ.apply_symm_apply]
  rw [he,Algebra.trace_eq_of_algEquiv]
  exact h

theorem different_stable (L : Type*) [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) {a : 𝓞 L}
    (ha : a ∈ differentIdeal ℤ (𝓞 L)) :
    RingOfIntegers.mapRingEquiv σ.toRingEquiv a ∈ differentIdeal ℤ (𝓞 L) := by
  let I := differentIdeal ℤ (𝓞 L)
  have hcoe : (I : FractionalIdeal (𝓞 L)⁰ L) =
      (dual ℤ ℚ (1 : FractionalIdeal (𝓞 L)⁰ L))⁻¹ :=
    coeIdeal_differentIdeal ℤ ℚ L (𝓞 L)
  have ha' : (a : L) ∈ (I : FractionalIdeal (𝓞 L)⁰ L) :=
    (mem_coeIdeal _).mpr ⟨a,ha,rfl⟩
  rw [hcoe, FractionalIdeal.mem_inv_iff (dual_ne_zero _ _ (by simp))] at ha'
  have hmem : σ (a:L) ∈ (I : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [hcoe,FractionalIdeal.mem_inv_iff (dual_ne_zero _ _ (by simp))]
    intro y hy
    have h := ha' (σ.symm y) (codifferent_stable L σ.symm hy)
    have h' := one_fractional_stable L σ h
    simpa [map_mul] using h'
  obtain ⟨b,hb,hb'⟩ := (mem_coeIdeal _).mp hmem
  have he : b=RingOfIntegers.mapRingEquiv σ.toRingEquiv a := by
    apply Subtype.ext
    exact hb'
  rw [←he]
  exact hb

theorem different_map_eq (L : Type*) [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) :
    (differentIdeal ℤ (𝓞 L)).map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom =
      differentIdeal ℤ (𝓞 L) := by
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (RingOfIntegers.mapRingEquiv σ.toRingEquiv).surjective).mp ha
    exact different_stable L σ hb
  · intro ha
    apply (Ideal.mem_map_iff_of_surjective _ (RingOfIntegers.mapRingEquiv σ.toRingEquiv).surjective).mpr
    refine ⟨RingOfIntegers.mapRingEquiv σ.symm.toRingEquiv a,different_stable L σ.symm ha,?_⟩
    apply Subtype.ext
    change σ (σ.symm (a:L))=(a:L)
    exact σ.apply_symm_apply _

#print axioms one_fractional_stable
#print axioms codifferent_stable
#print axioms different_stable
#print axioms different_map_eq


open Ideal UniqueFactorizationMonoid
open scoped Pointwise
theorem ideal_pow_dvd_iff_factor_count
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I P : Ideal R) (hI : I ≠ ⊥) (hP : Irreducible P) (k : ℕ) :
    P^k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  classical
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hP.ne_zero) hI,
    normalizedFactors_of_irreducible_pow hP, normalize_eq P, Multiset.le_iff_count]
  constructor
  · intro h
    simpa [Multiset.count_replicate] using h P
  · intro h Q
    by_cases he : Q=P
    · subst Q
      simpa [Multiset.count_replicate] using h
    · rw [Multiset.count_replicate,if_neg (Ne.symm he)]
      exact Nat.zero_le _

/-- Prime-ideal powers dividing the different are invariant under the
actual automorphism of the integer ring. -/
theorem different_prime_pow_transport (L : Type*) [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) (P : Ideal (𝓞 L)) (k : ℕ)
    (hP : P^k ∣ differentIdeal ℤ (𝓞 L)) :
    (σ • P)^k ∣ differentIdeal ℤ (𝓞 L) := by
  rw [Ideal.dvd_iff_le] at hP ⊢
  have h := Ideal.map_mono (f:=(RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom) hP
  rw [Ideal.map_pow,different_map_eq L σ] at h
  exact h

/-- The global trace test plus Galois conjugacy implies a uniform bound on
the exponent of each prime ideal in the different. No local monogeneity
or valuation-extension theorem is assumed. -/
theorem different_factor_count_lt (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) (hp : Nat.Prime p) (P : Ideal (𝓞 L))
    [hP : P.IsPrime] [hOver : P.LiesOver (Ideal.span {(p:ℤ)})]
    (hP0 : P≠⊥) :
    (normalizedFactors (differentIdeal ℤ (𝓞 L))).count P <
      Module.finrank ℚ L * (Module.finrank ℚ L+1) := by
  classical
  let d := Module.finrank ℚ L
  let k := d+1
  let B : Ideal ℤ := Ideal.span {(p:ℤ)}
  let J := B.map (algebraMap ℤ (𝓞 L))
  let D := differentIdeal ℤ (𝓞 L)
  have hB0 : B≠⊥ := Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp.ne_zero)
  letI : B.IsPrime := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  letI : B.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hB0
  letI : P.LiesOver B := hOver
  have hJ0 : J≠⊥ := (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))).not.mpr hB0
  have hD0 : D≠⊥ := differentIdeal_ne_bot
  by_contra! hh
  have hh' : d*k ≤ (normalizedFactors D).count P := hh
  have hPow : P^(d*k) ∣ D :=
    (ideal_pow_dvd_iff_factor_count D P hD0 (Ideal.prime_of_isPrime hP0 hP).irreducible _).mpr hh'
  have hDiv : J^k ∣ D := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hJ0) hD0,Multiset.le_iff_count]
    intro Q
    rw [normalizedFactors_pow,Multiset.count_nsmul]
    by_cases hq : Q∈normalizedFactors J
    · have hqPrime : Q.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor Q hq)
      letI : Q.IsPrime := hqPrime
      have hq0 : Q≠⊥ := (prime_of_normalized_factor Q hq).ne_zero
      have hqle : J ≤ Q := Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hq)
      have hcomap : B ≤ Q.comap (algebraMap ℤ (𝓞 L)) :=
        Ideal.map_le_iff_le_comap.mp hqle
      have hcomap' : B = Q.comap (algebraMap ℤ (𝓞 L)) :=
        (inferInstance : B.IsMaximal).eq_of_le (Ideal.comap_ne_top _ hqPrime.ne_top) hcomap
      letI : Q.LiesOver B := ⟨hcomap'⟩
      have hr : (normalizedFactors J).count Q ≤ d := by
        rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count B Q hJ0,
          ← Ideal.ramificationIdx'_eq_ramificationIdx B Q hB0]
        exact Ideal.ramificationIdx_le_finrank (S:=𝓞 L) (K:=ℚ) (L:=L) Q
      obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup B P Q (L ≃ₐ[ℚ] L)
      have hqPow : Q^(d*k) ∣ D := by
        rw [←hσ]
        exact different_prime_pow_transport L σ P (d*k) hPow
      have hqCount : d*k ≤ (normalizedFactors D).count Q :=
        (ideal_pow_dvd_iff_factor_count D Q hD0 (Ideal.prime_of_isPrime hq0 hqPrime).irreducible _).mp hqPow
      exact (Nat.mul_le_mul_left k hr).trans (by simpa [Nat.mul_comm] using hqCount)
    · rw [Multiset.count_eq_zero.mpr hq,mul_zero]
      exact Nat.zero_le _
  have hspan : J^k = Ideal.span {((p:ℤ)^k : 𝓞 L)} := by
    unfold J B
    rw [← Ideal.map_pow,Ideal.span_singleton_pow,Ideal.map_span]
    simp
  have hspan' : J^k = Ideal.span {((((p:ℤ)^k):ℤ) : 𝓞 L)} := by rw [Int.cast_pow]; exact hspan
  have hdvd : (p:ℤ)^k ∣ (d:ℤ) :=
    integer_span_divides_different_imp_dvd_degree L ((p:ℤ)^k) (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
      (by rw [←hspan']; exact Ideal.dvd_iff_le.mp hDiv)
  have hn : p^k ∣ d := by exact_mod_cast hdvd
  have hdpos : 0<d := Module.finrank_pos
  have hlarge : d < p^k := by
    have h2 : k < 2^k := Nat.lt_two_pow_self
    have h3 : 2^k ≤ p^k := Nat.pow_le_pow_left hp.two_le _
    exact (Nat.lt_succ_self d).trans (h2.trans_le h3)
  exact (not_lt_of_ge (Nat.le_of_dvd hdpos hn)) hlarge

#print axioms ideal_pow_dvd_iff_factor_count
#print axioms different_prime_pow_transport
#print axioms different_factor_count_lt


/-- A fixed ramification support and degree bound imply an explicit global
discriminant bound for genuine finite Galois extensions. -/
theorem discriminant_bound_of_support (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hSupport : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ NumberField.discr L → p ∈ S)
    (M : ℕ) (hM : Module.finrank ℚ L ≤ M) :
    (NumberField.discr L).natAbs ≤ (∏ p ∈ S, p) ^ (M*M*(M+1)) := by
  classical
  let d := Module.finrank ℚ L
  let c := M*(M+1)
  let A := ∏ p ∈ S, p
  let D := differentIdeal ℤ (𝓞 L)
  let J : Ideal (𝓞 L) := Ideal.span {(A : 𝓞 L)}
  have hA : 0<A := Finset.prod_pos (fun p hp => (hS p hp).pos)
  have hJ0 : J≠⊥ := Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hA.ne')
  have hD0 : D≠⊥ := differentIdeal_ne_bot
  have hDiv : D ∣ J^c := by
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hD0 (pow_ne_zero _ hJ0),Multiset.le_iff_count]
    intro P
    by_cases hPm : P ∈ normalizedFactors D
    · have hpPrime : P.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor P hPm)
      letI : P.IsPrime := hpPrime
      have hP0 : P≠⊥ := (prime_of_normalized_factor P hPm).ne_zero
      have hUnder0 : P.under ℤ ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hP0
      have hUnderP : (P.under ℤ).IsPrime := Ideal.IsPrime.under ℤ P
      obtain ⟨p,hp,hUnder⟩ := ((Ideal.isPrime_int_iff.mp hUnderP).resolve_left hUnder0)
      letI : P.LiesOver (Ideal.span {(p:ℤ)}) := ⟨hUnder.symm⟩
      have hPmax : P.IsMaximal := hpPrime.isMaximal hP0
      have hpdvd : (p:ℤ) ∣ NumberField.discr L := by
        by_contra hn
        have hu := (NumberField.not_dvd_discr_iff_forall_liesOver L (𝓞 L)
          (Nat.prime_iff_prime_int.mp hp)).mp hn P hPmax inferInstance
        exact ((not_dvd_differentIdeal_iff (A:=ℤ) (B:=𝓞 L)).mpr hu) (dvd_of_mem_normalizedFactors hPm)
      have hpS : p ∈ S := hSupport p hp hpdvd
      have hdivp : p ∣ A := Finset.dvd_prod_of_mem id hpS
      have hpMem : (p : 𝓞 L) ∈ P := by
        have hh : (p:ℤ) ∈ P.under ℤ := by rw [hUnder]; exact Ideal.mem_span_singleton_self _
        change algebraMap ℤ (𝓞 L) (p:ℤ) ∈ P at hh
        simpa using hh
      have hAMem : (A : 𝓞 L) ∈ P := by
        obtain ⟨b,hb⟩ := hdivp
        rw [hb,Nat.cast_mul]
        exact P.mul_mem_right _ hpMem
      have hPJ : P ∣ J := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hAMem)
      have hpc : c ≤ (normalizedFactors (J^c)).count P :=
        (ideal_pow_dvd_iff_factor_count (J^c) P (pow_ne_zero _ hJ0)
         (prime_of_normalized_factor P hPm).irreducible c).mp (pow_dvd_pow_of_dvd hPJ c)
      have hcnt : (normalizedFactors D).count P < d*(d+1) :=
        different_factor_count_lt L p hp P hP0
      have hc : d*(d+1)≤c := Nat.mul_le_mul hM (Nat.add_le_add_right hM 1)
      exact hcnt.le.trans (hc.trans hpc)
    · rw [Multiset.count_eq_zero.mpr hPm]
      exact Nat.zero_le _
  have hNorm : (NumberField.discr L).natAbs ∣ A^(d*c) := by
    have hh := map_dvd Ideal.absNorm hDiv
    rw [absNorm_differentIdeal L, map_pow] at hh
    have hJ : J.absNorm = A^d := by
      unfold J
      rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank]
    rw [hJ,←pow_mul] at hh
    exact hh
  have hpos : 0<A^(d*c) := pow_pos hA _
  have hle := Nat.le_of_dvd hpos hNorm
  have hexp : d*c≤M*M*(M+1) := by
    unfold c
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hM
  exact hle.trans (Nat.pow_le_pow_right (by omega : 0<A) hexp)

/-- The unramified-outside-S formulation follows by the existing
different/discriminant equivalence. -/
theorem discriminant_bound_of_unramified (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hU : ∀ p : ℕ, p.Prime → p ∉ S →
      Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p:ℤ)}))
    (M : ℕ) (hM : Module.finrank ℚ L ≤ M) :
    (NumberField.discr L).natAbs ≤ (∏ p ∈ S, p) ^ (M*M*(M+1)) := by
  apply discriminant_bound_of_support L S hS _ M hM
  intro p hp hpdvd
  by_contra hpS
  exact ((NumberField.not_dvd_discr_iff_isUnramifiedIn L (𝓞 L)
    (Nat.prime_iff_prime_int.mp hp)).mpr (hU p hp hpS)) hpdvd

#print axioms discriminant_bound_of_support
#print axioms discriminant_bound_of_unramified

end ATK.BSDTraceDualBound

