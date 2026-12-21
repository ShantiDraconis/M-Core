import ATK.BSDRefinada
import Mathlib.NumberTheory.Padics.RingHoms

namespace ATK.BSDMinimalModelTransport
open WeierstrassCurve IsDedekindDomain HeightOneSpectrum IsDiscreteValuationRing

section DVR
variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem maximal_discriminant
    (W : WeierstrassCurve K) [IsMinimal R W]
    (C : VariableChange K) [IsIntegral R (C • W)] :
    valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ := by
  let A := valuation_Δ_aux R W
  let B := valuation_Δ_aux R (C • W)
  have hh : B ≤ A := by
    by_contra hn
    have hAB : A ≤ B := le_of_lt (lt_of_not_ge hn)
    exact hn ((IsMinimal.val_Δ_maximal (R := R) (W := W)).2
      (j := C) (inferInstanceAs (IsIntegral R (C • W))) (by simpa only [one_smul] using hAB)
      |> fun h => by simpa only [one_smul] using h)
  change A.val ≥ B.val at hh
  simpa only [A, B, valuation_Δ_aux_eq_of_isIntegral] using hh

theorem lift_of_valuation_le_one {x : K}
    (h : valuation K (maximalIdeal R) x ≤ 1) : ∃ r : R, algebraMap R K r = x := by
  apply mem_integers_of_valuation_le_one K x
  intro v
  have hv : v = maximalIdeal R := by
    apply HeightOneSpectrum.ext
    exact IsLocalRing.eq_maximalIdeal (v.isPrime.isMaximal v.ne_bot)
  simpa only [hv] using h

theorem lift_change_of_equal_discriminant
    {W W' : WeierstrassCurve K} [IsIntegral R W] [IsIntegral R W']
    (C : VariableChange K) (hC : C • W = W')
    (hne : W.Δ ≠ 0)
    (hΔ : valuation K (maximalIdeal R) W'.Δ = valuation K (maximalIdeal R) W.Δ) :
    ∃ D : VariableChange R, D.baseChange K = C := by
  let v := valuation K (maximalIdeal R)
  rw [← hC, variableChange_Δ, map_mul, map_pow] at hΔ
  have hpow : (v (↑C.u⁻¹ : K)) ^ 12 = 1 :=
    mul_right_cancel₀ ((Valuation.ne_zero_iff v).mpr hne) (by simpa only [one_mul] using hΔ)
  have hv' : v (↑C.u⁻¹ : K) = 1 := (pow_eq_one_iff_of_nonneg (by exact zero_le) (by decide)).mp hpow
  have hv : v (↑C.u : K) = 1 := by
    simpa only [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] using hv'
  obtain ⟨r, hr⟩ := lift_of_valuation_le_one R K hv.le
  have hu : IsUnit r := by
    have he := (valuation_eq_one_iff_notMem (K := K) (maximalIdeal R)).mp
      (show v (algebraMap R K r) = 1 by rw [hr, hv])
    change r ∉ IsLocalRing.maximalIdeal R at he
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using he
  obtain ⟨u, rfl⟩ := hu
  exact variableChange_integral_of_u_integral hC hr

theorem lift_change_between_minimal
    {W W' : WeierstrassCurve K} [IsMinimal R W] [IsMinimal R W']
    (C : VariableChange K) (hC : C • W = W') (hne : W.Δ ≠ 0) :
    ∃ D : VariableChange R, D.baseChange K = C := by
  have hi : C⁻¹ • W' = W := by rw [← hC, inv_smul_smul]
  let _ : IsIntegral R (C • W) := hC.symm ▸ inferInstanceAs (IsIntegral R W')
  let _ : IsIntegral R (C⁻¹ • W') := hi.symm ▸ inferInstanceAs (IsIntegral R W)
  have h₁ := maximal_discriminant R K W C
  have h₂ := maximal_discriminant R K W' C⁻¹
  rw [hC] at h₁
  rw [hi] at h₂
  exact lift_change_of_equal_discriminant R K C hC hne (le_antisymm h₁ h₂)

theorem residue_change_between_minimal
    {W W' : WeierstrassCurve K} [IsMinimal R W] [IsMinimal R W']
    (C : VariableChange K) (hC : C • W = W') (hne : W.Δ ≠ 0) :
    ∃ D : VariableChange R, D.baseChange K = C ∧
      D.map (IsLocalRing.residue R) • W.reduction R = W'.reduction R := by
  obtain ⟨D, hd⟩ := lift_change_between_minimal R K C hC hne
  refine ⟨D, hd, ?_⟩
  have hi : (D • W.integralModel R).baseChange K =
      (W'.integralModel R).baseChange K := by
    rw [WeierstrassCurve.baseChange, ← map_variableChange,
      ← WeierstrassCurve.baseChange, baseChange_integralModel_eq,
      baseChange_integralModel_eq]
    change D.baseChange K • W = W'
    rw [hd]
    exact hC
  have he : D • W.integralModel R = W'.integralModel R := by
    ext <;> apply IsFractionRing.injective R K
    all_goals
      first
      | exact congrArg WeierstrassCurve.a₁ hi
      | exact congrArg WeierstrassCurve.a₂ hi
      | exact congrArg WeierstrassCurve.a₃ hi
      | exact congrArg WeierstrassCurve.a₄ hi
      | exact congrArg WeierstrassCurve.a₆ hi
  change _ • (W.integralModel R).map _ = (W'.integralModel R).map _
  rw [map_variableChange, he]

end DVR

/-- The additive valuation of an integral discriminant is nonnegative, so no integral
change of the conductor-32 equation can lower its discriminant exponent below six. -/
private theorem valuation_E32_change (C : VariableChange ℚ_[2]) :
    (C • ATK.L4Base.E32.baseChange ℚ_[2]).Δ.valuation =
      6 - 12 * (C.u : ℚ_[2]).valuation := by
  let W := ATK.L4Base.E32.baseChange ℚ_[2]
  have hw : W.Δ = (2 : ℚ_[2]) ^ 6 := by
    change ((ATK.L4Base.E32.baseChange ℚ_[2]).Δ) = _
    rw [WeierstrassCurve.baseChange, map_Δ]
    norm_num [ATK.L4Base.E32, ATK.CongruentCurve.E,
      WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hv : W.Δ.valuation = 6 := by
    rw [hw, Padic.valuation_pow]
    have hp := Padic.valuation_p (p := 2)
    norm_num at hp ⊢
  change (C • W).Δ.valuation = _
  rw [variableChange_Δ, Padic.valuation_mul (pow_ne_zero _ (Units.ne_zero _))
      (by rw [hw]; exact pow_ne_zero _ (by norm_num)),
      Padic.valuation_pow, Units.val_inv_eq_inv_val, Padic.valuation_inv, hv]
  push_cast
  ring
theorem no_smaller_E32_discriminant
    (C : VariableChange ℚ_[2])
    [IsIntegral ℤ_[2] (C • ATK.L4Base.E32.baseChange ℚ_[2])] :
    6 ≤ (C • ATK.L4Base.E32.baseChange ℚ_[2]).Δ.valuation := by
  let W := ATK.L4Base.E32.baseChange ℚ_[2]
  have hc := valuation_E32_change C
  change (C • W).Δ.valuation = _ at hc
  obtain ⟨d, hd⟩ := Δ_integral_of_isIntegral ℤ_[2] (C • W)
  have hn : 0 ≤ (C • W).Δ.valuation := by
    rw [← hd]
    change 0 ≤ (d : ℚ_[2]).valuation
    rw [PadicInt.valuation_coe]
    exact Int.natCast_nonneg _
  change 6 ≤ (C • W).Δ.valuation
  omega

set_option maxHeartbeats 1500000 in
theorem E32_isMinimal_at_two : IsMinimal ℤ_[2] (ATK.L4Base.E32.baseChange ℚ_[2]) := by
  let W := ATK.L4Base.E32.baseChange ℚ_[2]
  have hI : IsIntegral ℤ_[2] W := by
    refine ⟨⟨⟨0,0,0,-1,0⟩, ?_⟩⟩
    ext <;> simp [W, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]
  let _ := hI
  refine ⟨⟨by simpa only [one_smul] using hI, ?_⟩⟩
  intro C hC _
  let _ := hC
  have hV := no_smaller_E32_discriminant C
  rw [valuation_E32_change] at hV
  have hval : 0 ≤ ((↑C.u : ℚ_[2])⁻¹).valuation := by rw [Padic.valuation_inv]; omega
  let r : ℤ_[2] := Padic.lift _ ((Padic.norm_le_one_iff_val_nonneg _).mpr hval)
  let v := valuation ℚ_[2] (maximalIdeal ℤ_[2])
  have hmul : v (↑C.u⁻¹ : ℚ_[2]) ≤ 1 := by
    simpa only [v, r, Units.val_inv_eq_inv_val, PadicInt.algebraMap_apply, PadicInt.coe_lift] using
      (valuation_le_one (K := ℚ_[2]) (maximalIdeal ℤ_[2]) r)
  change (valuation_Δ_aux ℤ_[2] (C • W)).val ≤
    (valuation_Δ_aux ℤ_[2] ((1 : VariableChange ℚ_[2]) • W)).val
  rw [one_smul, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ, map_mul, map_pow]
  exact mul_le_of_le_one_left' (pow_le_one₀ (by exact zero_le) hmul)

theorem E32_transport_to_chosen_minimal_at_two :
    let W := ATK.L4Base.E32.baseChange ℚ_[2]
    letI : IsMinimal ℤ_[2] W := E32_isMinimal_at_two
    ∃ D : VariableChange ℤ_[2],
      D.baseChange ℚ_[2] • W = W.minimal ℤ_[2] ∧
      D.map (IsLocalRing.residue ℤ_[2]) • W.reduction ℤ_[2] =
        (W.minimal ℤ_[2]).reduction ℤ_[2] := by
  let W := ATK.L4Base.E32.baseChange ℚ_[2]
  let _ : IsMinimal ℤ_[2] W := E32_isMinimal_at_two
  let C := (W.exists_isMinimal ℤ_[2]).choose
  have hc : C • W = W.minimal ℤ_[2] := rfl
  have h₀ : W.Δ ≠ 0 := by
    intro hz
    have hv := valuation_E32_change (1 : VariableChange ℚ_[2])
    rw [one_smul] at hv
    change W.Δ.valuation = _ at hv
    rw [hz] at hv
    change (0 : ℚ_[2]).valuation = 6 - 12 * (1 : ℚ_[2]).valuation at hv
    norm_num at hv
  obtain ⟨D, hD, hr⟩ := residue_change_between_minimal ℤ_[2] ℚ_[2] C hc h₀
  exact ⟨D, by rw [hD]; exact hc, hr⟩

end ATK.BSDMinimalModelTransport
#print axioms ATK.BSDMinimalModelTransport.maximal_discriminant
#print axioms ATK.BSDMinimalModelTransport.lift_of_valuation_le_one
#print axioms ATK.BSDMinimalModelTransport.lift_change_of_equal_discriminant
#print axioms ATK.BSDMinimalModelTransport.lift_change_between_minimal

#print axioms ATK.BSDMinimalModelTransport.residue_change_between_minimal

#print axioms ATK.BSDMinimalModelTransport.no_smaller_E32_discriminant

#print axioms ATK.BSDMinimalModelTransport.E32_isMinimal_at_two

#print axioms ATK.BSDMinimalModelTransport.E32_transport_to_chosen_minimal_at_two
