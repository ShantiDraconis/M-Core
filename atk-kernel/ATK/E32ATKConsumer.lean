import ATK.CongruentCurve
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

open IsDedekindDomain NumberField WeierstrassCurve
-- `ATK.CongruentCurve.E` (y² = x³ − x) vem de `ATK.CongruentCurve`; a redefinição local
-- impedia importar os dois módulos juntos.
namespace ATK.PonteFatoresCurva32
def E32 (A : Type*) [CommRing A] : WeierstrassCurve A := ⟨0, 0, 0, -1, 0⟩

theorem E32_Δ (A : Type*) [CommRing A] : (E32 A).Δ = 64 := by
  simp only [E32, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring


local instance instFactPrimes (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
open Rat.HeightOneSpectrum IsDiscreteValuationRing
variable (v : HeightOneSpectrum (𝓞 ℚ))
noncomputable abbrev Rv := v.adicCompletionIntegers ℚ
noncomputable abbrev Kv := v.adicCompletion ℚ
noncomputable abbrev Wv : WeierstrassCurve (Kv v) := ATK.CongruentCurve.E.baseChange (Kv v)

theorem E_baseChange : (E32 (Rv v)).baseChange (Kv v) = Wv v := by
  ext <;> simp [E32, Wv, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]

instance integral_E : IsIntegral (Rv v) (Wv v) := ⟨⟨E32 _, (E_baseChange v).symm⟩⟩

theorem Δ_E : (Wv v).Δ = algebraMap (Rv v) (Kv v) 2 ^ 6 := by
  rw [← E_baseChange, WeierstrassCurve.baseChange, map_Δ, E32_Δ, ← map_pow]
  norm_num

theorem unidade_de_val {x : Kv v}
    (hx : HeightOneSpectrum.valuation (Kv v) (maximalIdeal (Rv v)) x = 1) :
    ∃ u : (Rv v)ˣ, algebraMap (Rv v) (Kv v) u = x := by
  have hmem : x ∈ MonoidHom.mker (HeightOneSpectrum.valuation (Kv v) (maximalIdeal (Rv v))) := by
    rw [MonoidHom.mem_mker]; exact hx
  rw [mker_valuation_eq_isUnitSubmonoid] at hmem
  obtain ⟨b, hb, rfl⟩ := Submonoid.mem_map.mp hmem
  exact ⟨((IsUnit.mem_submonoid_iff b).mp hb).unit, rfl⟩

theorem dois_nao_mem {p : ℕ} (hv : natGenerator v = p) (h2 : p ≠ 2) :
    (2 : 𝓞 ℚ) ∉ v.asIdeal := by
  intro h
  have hp : p.Prime := hv ▸ prime_natGenerator v
  have hmem : ((2 : ℕ) : ℤ) ∈ v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
    have := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) h
    rw [map_ofNat] at this
    rwa [Nat.cast_ofNat]
  have hd := (natGenerator_dvd_iff v).mpr hmem
  rw [hv] at hd
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

theorem dois_irredutivel (hv : natGenerator v = 2) : Irreducible (2 : Rv v) := by
  let e := (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  refine (MulEquiv.irreducible_iff e.toMulEquiv (x := 2)).mp ?_
  have h2e : e.toMulEquiv 2 = 2 := map_ofNat e 2
  rw [h2e]
  have hp := PadicInt.irreducible_p (p := (primesEquiv v : ℕ))
  have h : (((primesEquiv v : ℕ) : ℤ_[(primesEquiv v : ℕ)])) = 2 := by
    change ((natGenerator v : ℕ) : ℤ_[(primesEquiv v : ℕ)]) = 2
    rw [hv]; norm_num
  rwa [h] at hp

theorem val_dois (hv : natGenerator v = 2) :
    HeightOneSpectrum.valuation (Kv v) (maximalIdeal (Rv v)) (algebraMap (Rv v) (Kv v) 2) =
      WithZero.exp (-1 : ℤ) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_singleton _ (dois_irredutivel v hv).ne_zero
    ((irreducible_iff_uniformizer _).mp (dois_irredutivel v hv))


theorem val_dois_odd (h2 : (2 : 𝓞 ℚ) ∉ v.asIdeal) :
    HeightOneSpectrum.valuation (Kv v) (maximalIdeal (Rv v)) (algebraMap (Rv v) (Kv v) 2) = 1 := by
  have hu : IsUnit (2 : Rv v) := by
    apply IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
    have e : (2 : Rv v) = algebraMap (𝓞 ℚ) (Rv v) 2 := (map_ofNat (algebraMap (𝓞 ℚ) (Rv v)) 2).symm
    rw [e, IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply, IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_coe]
    exact v.valuation_eq_one_iff_notMem.mpr h2
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  exact IsLocalRing.notMem_maximalIdeal.mpr hu

theorem u_unidade_all :
    ∃ u : (Rv v)ˣ, algebraMap (Rv v) (Kv v) u = ((Wv v).exists_isMinimal (Rv v)).choose.u := by
  classical
  let R := Rv v
  let K := Kv v
  let W := Wv v
  let C := (W.exists_isMinimal R).choose
  let V := W.minimal R
  let f := HeightOneSpectrum.valuation K (maximalIdeal R)
  have hc : C • W = V := rfl
  have hi : C⁻¹ • V = W := by rw [← hc, inv_smul_smul]
  letI : IsIntegral R (C⁻¹ • V) := hi.symm ▸ inferInstanceAs (IsIntegral R W)
  have hlo : f W.Δ ≤ f V.Δ := by
    let A := valuation_Δ_aux R V
    let B := valuation_Δ_aux R (C⁻¹ • V)
    have hh : B ≤ A := by
      by_contra hn
      have hab : A ≤ B := le_of_lt (lt_of_not_ge hn)
      exact hn ((IsMinimal.val_Δ_maximal (R := R) (W := V)).2
        (j := C⁻¹) (inferInstanceAs (IsIntegral R (C⁻¹ • V))) (by simpa only [one_smul] using hab)
        |> fun h => by simpa only [one_smul] using h)
    change A.val ≥ B.val at hh
    simpa only [A, B, valuation_Δ_aux_eq_of_isIntegral, hi] using hh
  have hhi : f V.Δ ≤ 1 := by
    have h := (valuation_Δ_aux R V).property
    rw [valuation_Δ_aux_eq_of_isIntegral] at h
    exact h
  have hW : f W.Δ = WithZero.exp (if natGenerator v = 2 then (-6 : ℤ) else 0) := by
    change f (Wv v).Δ = _
    rw [Δ_E, map_pow]
    split_ifs with h
    · rw [val_dois v h, ← WithZero.exp_nsmul]
      norm_num
    · rw [val_dois_odd v (dois_nao_mem v rfl h)]
      simp
  have hpow : f V.Δ = (f (↑C.u⁻¹ : K)) ^ 12 * f W.Δ := by
    rw [← hc, variableChange_Δ, map_mul, map_pow]
  let x := f (↑C.u⁻¹ : K)
  have hx : x ≠ 0 := (Valuation.ne_zero_iff f).mpr (Units.ne_zero _)
  have eqv : f V.Δ = WithZero.exp (12 * WithZero.log x + (if natGenerator v = 2 then (-6 : ℤ) else 0)) := by
    rw [hpow, hW]
    change x ^ 12 * _ = _
    conv_lhs => rw [← WithZero.exp_log hx, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    simp [nsmul_eq_mul]
  rw [eqv, hW, WithZero.exp_le_exp] at hlo
  rw [eqv, WithZero.exp_le_one_iff] at hhi
  have hz : WithZero.log x = 0 := by split_ifs at hlo hhi <;> omega
  have hxone : x = 1 := by rw [← WithZero.exp_log hx, hz, WithZero.exp_zero]
  apply unidade_de_val v
  change f (↑C.u : K) = 1
  change f (↑C.u⁻¹ : K) = 1 at hxone
  rwa [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at hxone
#print axioms u_unidade_all
theorem reducao_vc (hu : ∃ u : (Rv v)ˣ,
      algebraMap (Rv v) (Kv v) u = ((Wv v).exists_isMinimal (Rv v)).choose.u) :
    ∃ C : VariableChange (IsLocalRing.ResidueField (Rv v)),
      ((Wv v).minimal (Rv v)).reduction (Rv v) = C • E32 _ := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨CR, hCR⟩ := variableChange_integral_of_u_integral (R := Rv v) (W := Wv v)
    (W' := (Wv v).minimal (Rv v)) (CK := ((Wv v).exists_isMinimal (Rv v)).choose) rfl hu
  have hI : integralModel (Rv v) ((Wv v).minimal (Rv v)) = CR • E32 (Rv v) := by
    apply map_injective (IsFractionRing.injective (Rv v) (Kv v))
    change (integralModel (Rv v) ((Wv v).minimal (Rv v))).baseChange (Kv v) =
      (CR • E32 (Rv v)).map (algebraMap (Rv v) (Kv v))
    rw [baseChange_integralModel_eq, ← map_variableChange]
    change ((Wv v).exists_isMinimal (Rv v)).choose • Wv v =
      CR.baseChange (Kv v) • (E32 (Rv v)).baseChange (Kv v)
    rw [hCR, E_baseChange]
  refine ⟨CR.map (IsLocalRing.residue (Rv v)), ?_⟩
  change (integralModel (Rv v) ((Wv v).minimal (Rv v))).map (IsLocalRing.residue (Rv v)) = _
  rw [hI, ← map_variableChange]
  congr 1
  all_goals ext <;> simp [E32]


/-- All places, with the exact original local-factor consumer. -/
theorem reducao_vc_all :
    ∃ C : VariableChange (IsLocalRing.ResidueField (Rv v)),
      ((Wv v).minimal (Rv v)).reduction (Rv v) = C • E32 _ :=
  reducao_vc v (u_unidade_all v)
#print axioms reducao_vc
#print axioms reducao_vc_all
end ATK.PonteFatoresCurva32
