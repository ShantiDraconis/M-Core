import E27Inert
import NativeEulerCoefficients555
open WeierstrassCurve IsDedekindDomain NumberField IsDiscreteValuationRing
open IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero Polynomial
namespace SGD.BSD.E27Local
open SGD.BSD.E27Inert SGD.BSD.NativeEulerPolynomial555
open SGD.BSD.NativeDyadicReduction552 SGD.BSD.NativeEulerReduction555
open SGD.BSD.NativeEulerCoefficients555
noncomputable section
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
theorem E27_integral : (E27 K).IsIntegral R :=
  ⟨⟨E27 R,by ext <;> simp [E27,baseChange,map_ofNat]⟩⟩
theorem E27_minimal_good (h3 : valuation K (maximalIdeal R) (3:K)=1) :
    (E27 K).HasGoodReduction R := by
  letI := E27_integral R (K:=K)
  have hv : valuation K (maximalIdeal R) (E27 K).Δ=1 := by
    rw [E27_delta,Valuation.map_neg,map_pow,h3,one_pow]
  letI := small_discriminant_isMinimal R (E27 K) 0 (by omega) (by simpa using hv)
  exact ⟨hv⟩
theorem E27_minimal_additive (h3 : valuation K (maximalIdeal R) (3:K)=exp (-1:ℤ)) :
    (E27 K).HasAdditiveReduction R := by
  letI := E27_integral R (K:=K)
  have hv : valuation K (maximalIdeal R) (E27 K).Δ=exp (-9:ℤ) := by
    rw [E27_delta,Valuation.map_neg,map_pow,h3,←exp_nsmul]
    congr 1 <;> norm_num
  letI := small_discriminant_isMinimal R (E27 K) (-9) (by omega) hv
  exact ⟨by rw [hv,exp_lt_one_iff]; omega,by simp [E27_c4]⟩
variable (p : Nat.Primes)
local notation "D" => (adicCompletionIntegers ℚ (primePlace p))
local notation "F" => (adicCompletion ℚ (primePlace p))
local notation "κ" => (ResidueField D)
local instance : Fact p.val.Prime := ⟨p.property⟩
local instance : Fintype κ := Fintype.ofEquiv (ZMod p.val) (residueIso p).symm.toEquiv
theorem valuation_three_unit (hp : p.val ≠ 3) :
    valuation F (maximalIdeal D) (3:F)=1 := by
  have hm : algebraMap D F (3:D) = (3:F) := by rw [show (3:D)=1+1+1 by norm_num,map_add,map_add,map_one]; norm_num
  rw [←hm]
  apply (valuation_eq_one_iff_notMem (K:=F) (v:=maximalIdeal D)).mpr
  intro hi
  have hz : residue D (3:D)=0 := (residue_eq_zero_iff _).mpr hi
  have hz' := congrArg (residueIso p) hz
  simp only [map_ofNat,map_zero] at hz'
  exact hp (((Nat.prime_three.dvd_iff_eq p.property.ne_one).mp
    ((ZMod.natCast_eq_zero_iff 3 p.val).mp (by exact_mod_cast hz'))).symm)
theorem valuation_three_uniformizer (hp : p.val = 3) :
    valuation F (maximalIdeal D) (3:F)=exp (-1:ℤ) := by
  let e : ℤ_[p.val] ≃+* D := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).toRingEquiv
  have hi : Irreducible (3:D) := by
    have h := (PadicInt.irreducible_p (p:=p.val)).map e.toMulEquiv
    change Irreducible (e (p.val:ℤ_[p.val])) at h
    rw [map_natCast,hp] at h
    exact h
  have hv : (IsDiscreteValuationRing.maximalIdeal D).intValuation (3:D)=exp (-1:ℤ) :=
    intValuation_singleton _ hi.ne_zero hi.maximalIdeal_eq
  have hm : algebraMap D F (3:D)=(3:F) := by rw [show (3:D)=1+1+1 by norm_num,map_add,map_add,map_one]; norm_num
  rw [←hm,valuation_of_algebraMap]
  exact hv
theorem E27_global_minimal : (E27 F).IsMinimal D := by
  by_cases hp : p.val=3
  · exact (E27_minimal_additive D (valuation_three_uniformizer p hp)).toIsMinimal
  · exact (E27_minimal_good D (valuation_three_unit p hp)).toIsMinimal
local instance : (E27 F).IsMinimal D := E27_global_minimal p
theorem E27_integralModel : integralModel D (E27 F)=E27 D := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective D F)
  change (integralModel D (E27 F)).baseChange F = (E27 D).baseChange F
  rw [baseChange_integralModel_eq]
  apply WeierstrassCurve.ext
  · simp [E27,baseChange]
  · simp [E27,baseChange]
  · simp [E27,baseChange]
  · simp [E27,baseChange]
  · change (-7:F) = algebraMap D F (-7:D)
    rw [map_neg,map_ofNat]
theorem E27_reduction : (E27 F).reduction D=E27 κ := by
  rw [reduction,E27_integralModel]
  ext <;> simp [E27,map_ofNat]
theorem E27_nonsing (hp : p.val ≠ 3) : (E27 κ).IsElliptic := by
  rw [isElliptic_iff,E27_delta,isUnit_iff_ne_zero,neg_ne_zero]
  apply pow_ne_zero
  intro h
  have h' := congrArg (residueIso p) h
  simp only [map_ofNat,map_zero] at h'
  exact hp (((Nat.prime_three.dvd_iff_eq p.property.ne_one).mp
    ((ZMod.natCast_eq_zero_iff 3 p.val).mp (by exact_mod_cast h'))).symm)
theorem E27_delta_ne : (E27 F).Δ≠0 := by
  rw [E27_delta]
  apply neg_ne_zero.mpr
  have h : (3:ℚ)≠0 := by norm_num
  have hm : algebraMap ℚ F (3:ℚ) = (3:F) := by rw [show (3:ℚ)=1+1+1 by norm_num,map_add,map_add,map_one]; norm_num
  exact pow_ne_zero _ (hm ▸ (map_ne_zero (algebraMap ℚ F)).mpr h)
theorem E27_selected_good (hp : p.val ≠ 3) : ((E27 F).minimal D).HasGoodReduction D := by
  obtain ⟨C,hC⟩ := selected_integral_change_reduction D (E27 F) (E27_delta_ne p)
  rw [hasGoodReduction_iff_isElliptic_reduction,←hC,E27_reduction]
  letI := E27_nonsing p hp
  infer_instance
theorem E27_inert_native_card (hp : p.val % 3 = 2) :
    Nat.card (((E27 F).minimal D).reduction D).toAffine.Point=p.val+1 := by
  letI := E27_nonsing p (by omega)
  rw [selected_reduction_card D (E27 F) (E27_delta_ne p),E27_reduction]
  have hc : Fintype.card κ = p.val := residue_card p
  rw [E27_inert_point_card κ (by rw [hc]; exact hp),hc]
theorem E27_inert_localPolynomial (hp : p.val % 3=2) :
    (E27 F).localPolynomial D = 1 + C (p.val:ℤ)*X^2 := by
  classical
  unfold localPolynomial
  simp only [if_pos (E27_selected_good p (by omega))]
  rw [E27_inert_native_card p hp,residue_natCard]
  push_cast
  simp
theorem E27_triadic_localPolynomial (hp : p.val=3) :
    (E27 F).localPolynomial D=1 := by
  classical
  have h := E27_minimal_additive D (valuation_three_uniformizer p hp)
  have hval := chosen_minimal_preserves D (E27 F) (E27_delta_ne p)
  have ha : ((E27 F).minimal D).HasAdditiveReduction D := by
    exact ⟨by rw [hval.1]; exact h.badReduction,by rw [hval.2]; exact h.additiveReduction⟩
  unfold localPolynomial
  rw [if_neg ha.not_hasGoodReduction,
    if_neg (fun hS => (HasAdditiveReduction.not_hasMultiplicativeReduction _ ha) hS.toHasMultiplicativeReduction),
    if_neg (HasAdditiveReduction.not_hasMultiplicativeReduction _ ha)]
#print axioms E27_integral
#print axioms E27_minimal_good
#print axioms E27_minimal_additive
#print axioms valuation_three_unit
#print axioms valuation_three_uniformizer
#print axioms E27_global_minimal
#print axioms E27_integralModel
#print axioms E27_reduction
#print axioms E27_nonsing
#print axioms E27_selected_good
#print axioms E27_inert_native_card
#print axioms E27_inert_localPolynomial
#print axioms E27_triadic_localPolynomial
end
end SGD.BSD.E27Local
