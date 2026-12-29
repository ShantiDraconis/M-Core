import ATK.BSDContinuationBound
import ATK.BSDCoefLider

namespace ATK.BSDRefinedFiniteForced

open ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base

theorem finiteSha_of_exact_leading_coefficient (E : WeierstrassCurve ℚ)
    (Lc : LFunctionContinued E)
    (h : coefLider Lc = ((periodo E * regulador E * tamagawa E * Nat.card (sha E) /
      (ordemTorsao E : ℝ) ^ 2 : ℝ) : ℂ)) :
    Finite (sha E) := by
  have hn := ATK.BSDCoefLider.coefLider_ne_zero Lc
    (ATK.BSDContinuationBound.finite_order_of_continuation Lc.continuacao)
  by_contra hf
  letI : Infinite (sha E) := not_finite_iff_infinite.mp hf
  have hz : Nat.card (sha E) = 0 := Nat.card_eq_zero_of_infinite
  rw [hz] at h
  norm_num at h
  exact hn h

theorem formula_iff_exact_leading_coefficient (E : WeierstrassCurve ℚ) :
    FormulaRefinada E ↔ ∃ Lc : LFunctionContinued E,
      coefLider Lc = ((periodo E * regulador E * tamagawa E * Nat.card (sha E) /
      (ordemTorsao E : ℝ) ^ 2 : ℝ) : ℂ) := by
  constructor
  · exact And.right
  · rintro ⟨Lc,h⟩
    exact ⟨finiteSha_of_exact_leading_coefficient E Lc h, Lc,h⟩

/-- Only the exact leading-coefficient identity and entire continuation
remain as independent data; finiteness of Sha is forced. -/
def ExactLeadingCoefficientGlobal : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ Lc : LFunctionContinued E,
      coefLider Lc = ((periodo E * regulador E * tamagawa E * Nat.card (sha E) /
        (ordemTorsao E : ℝ) ^ 2 : ℝ) : ℂ)

theorem refinedOpen_iff_exact_global :
    ATK.Conditional.BSD.RefinedOpen modeloCompleto ↔ ExactLeadingCoefficientGlobal := by
  rw [refinedOpen_iff]
  constructor
  · intro h E hE
    exact (formula_iff_exact_leading_coefficient E).mp (h E hE)
  · intro h E hE
    exact (formula_iff_exact_leading_coefficient E).mpr (h E hE)

end ATK.BSDRefinedFiniteForced

#print axioms ATK.BSDRefinedFiniteForced.finiteSha_of_exact_leading_coefficient
#print axioms ATK.BSDRefinedFiniteForced.formula_iff_exact_leading_coefficient

#print axioms ATK.BSDRefinedFiniteForced.refinedOpen_iff_exact_global
