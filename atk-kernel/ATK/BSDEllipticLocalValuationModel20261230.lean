import ATK.BSDEllipticFiniteBadPlaces20261230
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic

open Classical WeierstrassCurve IsDedekindDomain HeightOneSpectrum NumberField
open scoped algebraMap
namespace ATK.BSDEllipticLocalValuationModel
open ATK.BSDEllipticFiniteBadPlaces

/-- The original equation, not a different minimal model, has integral
coefficients and unit discriminant and multiplier outside the explicit
bad-place support. -/
theorem original_integral_model_at_good_place
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : n ≠ 0)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p ∉ badPlaces E n) :
    ∃ W0 : WeierstrassCurve (p.adicCompletionIntegers ℚ),
      W0.baseChange (p.adicCompletion ℚ) = E.baseChange (p.adicCompletion ℚ) ∧
      IsUnit W0.Δ ∧ IsUnit (n : p.adicCompletionIntegers ℚ) := by
  classical
  let R := p.adicCompletionIntegers ℚ
  let K := p.adicCompletion ℚ
  let W := E.baseChange K
  have hp' := hp
  simp only [badPlaces,Set.mem_union,not_or,Support,Set.mem_setOf_eq,not_lt] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h6⟩,hΔ⟩,hΔinv⟩,hninv⟩
  have lift (a : ℚ) (ha : p.valuation ℚ a ≤ 1) :
      ∃ r : R, algebraMap R K r=algebraMap ℚ K a := by
    refine ⟨⟨algebraMap ℚ K a,?_⟩,rfl⟩
    rw [mem_adicCompletionIntegers]
    change Valued.v (algebraMap ℚ (p.adicCompletion ℚ) a) ≤ 1
    rw [algebraMap_adicCompletion,Function.comp_apply,Algebra.algebraMap_self_apply,adicCompletion.valued_coe]
    exact ha
  have hW : IsIntegral R W := by
    apply isIntegral_of_exists_lift
    all_goals first | exact lift E.a₁ h1 | exact lift E.a₂ h2 | exact lift E.a₃ h3 | exact lift E.a₄ h4 | exact lift E.a₆ h6
  letI := hW
  let W0 := W.integralModel R
  have hΔ0 : E.Δ ≠ 0 := (E.isUnit_Δ).ne_zero
  have hΔv : p.valuation ℚ E.Δ=1 := by
    apply le_antisymm hΔ
    rw [map_inv₀] at hΔinv
    rcases inv_le_one_iff₀.mp hΔinv with h|h
    · exact ((by simpa [hΔ0] : p.valuation ℚ E.Δ≠0) (le_antisymm h zero_le)).elim
    · exact h
  have hgn : p.valuation ℚ (n:ℚ)=1 := (good_and_n_unit_outside_badPlaces E n hn p hp').2
  refine ⟨W0,baseChange_integralModel_eq R W,?_,?_⟩
  · apply adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
    change Valued.v (algebraMap R K W0.Δ)=1
    rw [show algebraMap R K W0.Δ = W.Δ from integralModel_Δ_eq R W]
    rw [show W.Δ = algebraMap ℚ K E.Δ by simp [W,WeierstrassCurve.baseChange,map_Δ]]
    change Valued.v (algebraMap ℚ (p.adicCompletion ℚ) E.Δ)=1
    rw [algebraMap_adicCompletion,Function.comp_apply,Algebra.algebraMap_self_apply,adicCompletion.valued_coe]
    exact hΔv
  · apply adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
    change Valued.v (algebraMap R K (n:R))=1
    rw [map_natCast]
    have hh : Valued.v (algebraMap ℚ (p.adicCompletion ℚ) (n:ℚ))=1 := by
      rw [algebraMap_adicCompletion,Function.comp_apply,Algebra.algebraMap_self_apply,adicCompletion.valued_coe]
      exact hgn
    simpa only [map_natCast] using hh

/-- Construct an actual good model in a valuation subring of the actual
algebraic closure of the completion. The local-ring embedding is retained. -/
theorem exists_local_valuation_model
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (hn : n ≠ 0)
    (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p ∉ badPlaces E n) :
    ∃ (V : ValuationSubring (AlgebraicClosure (p.adicCompletion ℚ)))
      (g : p.adicCompletionIntegers ℚ →+* V)
      (W0 : WeierstrassCurve V),
      IsLocalHom g ∧
      V.subtype.comp g =
        (algebraMap (p.adicCompletion ℚ) (AlgebraicClosure (p.adicCompletion ℚ))).comp
          (algebraMap (p.adicCompletionIntegers ℚ) (p.adicCompletion ℚ)) ∧
      W0.map V.subtype = E.baseChange (AlgebraicClosure (p.adicCompletion ℚ)) ∧
      IsUnit W0.Δ ∧ IsUnit (n : V) := by
  classical
  let K := p.adicCompletion ℚ
  let R := p.adicCompletionIntegers ℚ
  let A := AlgebraicClosure K
  let f : R →+* A := (algebraMap K A).comp (algebraMap R K)
  obtain ⟨V, hV, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : R →+* V := f.codRestrict V.toSubring hV
  obtain ⟨W0,hW,hD,hnunit⟩ := original_integral_model_at_good_place E n hn p hp
  refine ⟨V,g,W0.map g,hlocal, rfl,?_,?_,?_⟩
  · rw [map_map]
    change W0.map f = E.baseChange A
    rw [← map_map]
    change (W0.baseChange K).baseChange A = _
    rw [hW]
    ext <;> simp [WeierstrassCurve.baseChange,← IsScalarTower.algebraMap_apply]
  · rw [map_Δ]
    exact hD.map g
  · convert hnunit.map g using 1
    rw [map_natCast]

#print axioms original_integral_model_at_good_place
#print axioms exists_local_valuation_model
end ATK.BSDEllipticLocalValuationModel
