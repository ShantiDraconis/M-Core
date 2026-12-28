import ATK.BSDEulerE32HasseProducer
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Tactic.LinearCombination
open Finset Polynomial WeierstrassCurve IsDedekindDomain NumberField
namespace ATK.BSDEulerE32MinimalHasse
section Mudanca

variable {F : Type*} [Field F]

/-- `(C • W)(x, y) = 0 ⟺ W(u²x + r, u³y + u²sx + t) = 0`. -/
theorem equacao_mudanca (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.equation_iff', Affine.equation_iff', variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  have key : ∀ a b : F, a = (C.u : F) ^ 6 * b → (b = 0 ↔ a = 0) := fun a b h => by
    rw [h, mul_eq_zero]
    simp [hu]
  apply key
  first
  | (field_simp; ring)
  | field_simp
  | ring

/-- A bijeção afim `(x, y) ↦ (u²x + r, u³y + u²sx + t)`. -/
noncomputable def cambio (C : VariableChange F) : F × F ≃ F × F where
  toFun p := (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.u ^ 2 * C.s * p.1 + C.t)
  invFun q := ((q.1 - C.r) / C.u ^ 2, (q.2 - C.s * (q.1 - C.r) - C.t) / C.u ^ 3)
  left_inv p := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    refine Prod.ext ?_ ?_ <;> dsimp only <;>
      first
      | (field_simp; ring)
      | field_simp
      | ring
  right_inv q := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    refine Prod.ext ?_ ?_ <;> dsimp only <;>
      first
      | (field_simp; ring)
      | field_simp
      | ring

/-- **`#(C • W)(F) = #W(F)`**. -/
theorem card_pontos_mudanca (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have e : {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
    (cambio C).subtypeEquiv (fun p => equacao_mudanca W C p.1 p.2)
  exact Nat.card_congr ((Affine.pointEquiv (C • W).toAffine).trans
    (e.optionCongr.trans (Affine.pointEquiv W.toAffine).symm))

end Mudanca

/-! ## 3. A redução do modelo minimal -/

section Minimal

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Se o modelo integral de `W` tem `Δ` unidade e o modelo minimal tem redução boa, a redução do
modelo minimal é `C̄ • W̄` para alguma mudança de variáveis `C̄` sobre o corpo residual. -/
theorem reducao_minimal (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : IsUnit (integralModel R W).Δ) (hgood : (W.minimal R).HasGoodReduction R) :
    ∃ C : VariableChange (IsLocalRing.ResidueField R),
      (W.minimal R).reduction R = C • (integralModel R W).map (IsLocalRing.residue R) := by
  set CK := (W.exists_isMinimal R).choose with hCK
  have hmin : W.minimal R = CK • W := rfl
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  -- o Δ do modelo minimal é unidade de `R`
  have hΔ' : IsUnit (integralModel R (W.minimal R)).Δ := by
    have h := hgood.goodReduction
    rw [← integralModel_Δ_eq R (W.minimal R), HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff] at h
    exact IsLocalRing.notMem_maximalIdeal.mp h
  -- `u¹² = w` com `w = Δ(W)/Δ(W_min)` unidade de `R`
  have e1 := integralModel_Δ_eq R W
  have e2 := integralModel_Δ_eq R (W.minimal R)
  have hΔK : (W.minimal R).Δ = ((CK.u⁻¹ : Kˣ) : K) ^ 12 * W.Δ := by
    rw [hmin, variableChange_Δ]
  set a : K := ((CK.u : Kˣ) : K) with ha
  set ai : K := ((CK.u⁻¹ : Kˣ) : K) with hai
  have haai : a * ai = 1 := Units.mul_inv CK.u
  have h2' : (a * ai) ^ 12 = 1 := by rw [haai, one_pow]
  set w : Rˣ := hΔ.unit * hΔ'.unit⁻¹ with hw
  have hM : algebraMap R K (integralModel R (W.minimal R)).Δ =
      ai ^ 12 * algebraMap R K (integralModel R W).Δ := by
    rw [e2, hΔK, e1]
  have hinvM : algebraMap R K ((hΔ'.unit⁻¹ : Rˣ) : R) *
      algebraMap R K (integralModel R (W.minimal R)).Δ = 1 := by
    rw [← map_mul, IsUnit.val_inv_mul, map_one]
  have h1 : algebraMap R K ((hΔ'.unit⁻¹ : Rˣ) : R) *
      (ai ^ 12 * algebraMap R K (integralModel R W).Δ) = 1 := by
    rw [← hM]; exact hinvM
  have hu12 : a ^ 12 = algebraMap R K (w : R) := by
    rw [hw, Units.val_mul, map_mul, IsUnit.unit_spec]
    linear_combination (-(a ^ 12)) * h1 +
      (algebraMap R K (integralModel R W).Δ * algebraMap R K ((hΔ'.unit⁻¹ : Rˣ) : R)) * h2'
  have hw1 : algebraMap R K ((w⁻¹ : Rˣ) : R) * algebraMap R K (w : R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hai12 : ai ^ 12 = algebraMap R K ((w⁻¹ : Rˣ) : R) := by
    linear_combination (algebraMap R K ((w⁻¹ : Rˣ) : R)) * h2' -
      ai ^ 12 * algebraMap R K ((w⁻¹ : Rˣ) : R) * hu12 - ai ^ 12 * hw1
  -- `u` e `u⁻¹` são inteiros sobre `R` (raízes de `X¹² − w`, `X¹² − w⁻¹`)
  obtain ⟨aR, haR⟩ : ∃ y : R, algebraMap R K y = a :=
    IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 12 - C (w : R), monic_X_pow_sub_C _ (by norm_num),
      by simp [hu12]⟩
  obtain ⟨bR, hbR⟩ : ∃ y : R, algebraMap R K y = ai :=
    IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 12 - C ((w⁻¹ : Rˣ) : R),
      monic_X_pow_sub_C _ (by norm_num), by simp [hai12]⟩
  let uR : Rˣ := ⟨aR, bR, hinj (by rw [map_mul, haR, hbR, haai, map_one]),
    hinj (by rw [map_mul, haR, hbR, mul_comm, haai, map_one])⟩
  have huR : algebraMap R K (uR : R) = ((CK.u : Kˣ) : K) := haR
  obtain ⟨CR, hCR⟩ := variableChange_integral_of_u_integral (R := R) hmin.symm huR
  -- o modelo integral do minimal é `CR • W_R`
  have hmodel : integralModel R (W.minimal R) = CR • integralModel R W := by
    refine WeierstrassCurve.map_injective hinj ?_
    show (integralModel R (W.minimal R)).map (algebraMap R K) =
      (CR • integralModel R W).map (algebraMap R K)
    rw [← map_variableChange]
    show (integralModel R (W.minimal R))⁄K = (CR.baseChange K) • (integralModel R W)⁄K
    rw [baseChange_integralModel_eq R (W.minimal R), baseChange_integralModel_eq R W, hCR]
    exact hmin
  refine ⟨CR.map (IsLocalRing.residue R), ?_⟩
  show (integralModel R (W.minimal R)).map (IsLocalRing.residue R) = _
  rw [hmodel, map_variableChange]

end Minimal


section LocalHasse
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]

theorem minimal_trace_hasse (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : IsUnit (integralModel R W).Δ) (hgood : (W.minimal R).HasGoodReduction R)
    (hchar : ringChar (IsLocalRing.ResidueField R) ≠ 2)
    (h1 : ((integralModel R W).map (IsLocalRing.residue R)).a₁ = 0)
    (h2 : ((integralModel R W).map (IsLocalRing.residue R)).a₂ = 0)
    (h3 : ((integralModel R W).map (IsLocalRing.residue R)).a₃ = 0)
    (h4 : ((integralModel R W).map (IsLocalRing.residue R)).a₄ = -1)
    (h6 : ((integralModel R W).map (IsLocalRing.residue R)).a₆ = 0) :
    ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
      (Nat.card ((W.minimal R).reduction R).toAffine.Point : ℤ))^2 ≤
      4 * (Nat.card (IsLocalRing.ResidueField R) : ℤ) := by
  set Wb := (integralModel R W).map (IsLocalRing.residue R) with hWb
  haveI : Wb.IsElliptic := ⟨by
    show IsUnit (IsLocalRing.residue R (integralModel R W).Δ)
    exact hΔ.map _⟩
  obtain ⟨Cb,hCb⟩ := reducao_minimal R W hΔ hgood
  rw [hCb,card_pontos_mudanca,Nat.card_eq_fintype_card]
  exact ATK.BSDEulerE32.hasse_pontos_full_odd_field Wb h1 h2 h3 h4 h6 hchar

end LocalHasse
end ATK.BSDEulerE32MinimalHasse
#print axioms ATK.BSDEulerE32MinimalHasse.equacao_mudanca
#print axioms ATK.BSDEulerE32MinimalHasse.card_pontos_mudanca
#print axioms ATK.BSDEulerE32MinimalHasse.reducao_minimal
#print axioms ATK.BSDEulerE32MinimalHasse.minimal_trace_hasse

