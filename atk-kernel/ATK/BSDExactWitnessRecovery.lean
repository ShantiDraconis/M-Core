import ATK.BSDEulerE32
import ATK.BSDInvariantes
import ATK.PonteModularCurva32
import Mathlib.Tactic
open IsDedekindDomain NumberField Polynomial WeierstrassCurve
namespace ATK.BSDEulerE32
theorem h2_of_residue_card_mod_four (v : HeightOneSpectrum (𝓞 ℚ))
    (h3 : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) % 4 = 3) :
    (2 : 𝓞 ℚ) ∉ v.asIdeal := by
  classical
  let R := v.adicCompletionIntegers ℚ
  let F := IsLocalRing.ResidueField R
  haveI : Finite F := Nat.finite_of_card_ne_zero (by
    intro h
    change Nat.card F % 4 = 3 at h3
    omega)
  letI : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F % 4 = 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact h3
  have hcar : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    omega
  intro hv
  have hval : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ 2) < 1 := by
    apply (v.valuation_lt_one_iff_dvd (K := ℚ) 2).mpr
    exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv)
  have hmem : (2 : R) ∈ IsLocalRing.maximalIdeal R := by
    apply (Valuation.mem_maximalIdeal_iff _ (Valued.v : Valuation (v.adicCompletion ℚ) _)).mpr
    change Valued.v ((2 : R) : v.adicCompletion ℚ) < 1
    have he : ((2 : R) : v.adicCompletion ℚ) =
        ((algebraMap (𝓞 ℚ) (v.adicCompletion ℚ)) 2) := by
      rw [map_ofNat]
      exact map_ofNat R.subtype 2
    rw [he]
    erw [v.valuedAdicCompletion_eq_valuation (K := ℚ) (2 : 𝓞 ℚ)]
    exact hval
  have hzero : (2 : F) = 0 := by
    change (2 : IsLocalRing.ResidueField R) = 0
    rw [← map_ofNat (IsLocalRing.residue R) 2]
    exact (IsLocalRing.residue_eq_zero_iff (2 : R)).mpr hmem
  exact Ring.two_ne_zero hcar hzero

/-- The residue-cardinality condition itself excludes the prime over two. -/
theorem polinomioLocal_E32_of_residue_card (v : HeightOneSpectrum (𝓞 ℚ))
    (h3 : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) % 4 = 3) :
    (ATK.L4Base.E32.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
      1 + C (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) : ℤ) * X ^ 2 :=
  polinomioLocal_E32 v (h2_of_residue_card_mod_four v h3) h3
end ATK.BSDEulerE32
namespace ATK.BSDInvariantes
theorem rank_zero_of_every_point_torsion {G : Type*} [AddCommGroup G]
    (ht : ∀ P : G, ∃ n : ℕ, n > 0 ∧ n • P = 0) :
    Module.rank ℤ G = 0 := by
  apply rank_eq_zero_iff.mpr
  intro P
  obtain ⟨n, hn0, hnP⟩ := ht P
  refine ⟨(n : ℤ), by exact_mod_cast hn0.ne', ?_⟩
  simpa using hnP

theorem postoMW_toNat_zero_of_every_point_torsion {G : Type*} [AddCommGroup G]
    (ht : ∀ P : G, ∃ n : ℕ, n > 0 ∧ n • P = 0) :
    (Cardinal.toENat (Module.rank ℤ G)).toNat = 0 := by
  simp [rank_zero_of_every_point_torsion ht]

/-- The existing torsion hypothesis determines the rank; do not require it twice. -/
theorem regulador_of_torsao_only {E : WeierstrassCurve ℚ}
    (ht : ∀ P : E.toAffine.Point, P ∈ AddCommGroup.torsion E.toAffine.Point) :
    regulador E = 1 := by
  apply regulador_of_torsao ?_ ht
  unfold ATK.LigacaoBSD.postoMW
  exact postoMW_toNat_zero_of_every_point_torsion
    (fun P => isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion _).mp (ht P)))
end ATK.BSDInvariantes

namespace ATK.AtaqueBSD
/-- Reuse the three historically certified, curve-specific inputs. -/
theorem clay_curva32_de_pontes_recovered :
    ∃ G : ℂ → ℂ, ATK.LigacaoBSD.Continuacao ATK.CongruentCurve.E G ∧
      analyticOrderAt G 1 = ATK.LigacaoBSD.postoMW ATK.CongruentCurve.E :=
  clay_curva32_de_pontes ATK.PonteModularCurva32.ponteModular_curva32
    ATK.PonteFatoresCurva32.cotaCoef_curva32
    ⟨ATK.PonteModularCurva32.Lcurva32, ATK.PonteModularCurva32.existe_continuacao⟩
end ATK.AtaqueBSD

#print axioms ATK.BSDEulerE32.h2_of_residue_card_mod_four
#print axioms ATK.BSDEulerE32.polinomioLocal_E32_of_residue_card
#print axioms ATK.BSDInvariantes.rank_zero_of_every_point_torsion
#print axioms ATK.BSDInvariantes.regulador_of_torsao_only
#print axioms ATK.AtaqueBSD.clay_curva32_de_pontes_recovered
