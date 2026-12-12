import ATK.BSDEulerLocalCoefficients
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Elementary estimates at finite residue fields

The fiber over an affine x-coordinate contains at most a point and its negation.
Together with the point at infinity this gives the trace bound without Hasse.
-/

namespace ATK.BSDEulerPointCount

open WeierstrassCurve
open ATK.BSDEulerLocalCoefficients ATK.BSDLocalFactors

variable {F : Type*} [Field F] (W : Affine F)

private noncomputable def representative (x : F) : W.Point := by
  classical
  exact if h : ∃ P : W.Point, P.xRep = ![x, 1] then h.choose else .zero

private theorem representative_spec (x : F) (h : ∃ P : W.Point, P.xRep = ![x, 1]) :
    (representative W x).xRep = ![x, 1] := by
  classical
  simpa only [representative, dite_eq_left h] using h.choose_spec

private noncomputable def pointCode : W.Point → Option (F × Bool) := by
  classical
  exact fun P => match P with
    | .zero => none
    | .some x _ _ => some (x, decide (P = representative W x))

private theorem pointCode_injective : Function.Injective (pointCode W) := by
  classical
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hQ => simp [pointCode] at h
  | some x y hP =>
    cases Q with
    | zero => simp [pointCode] at h
    | some x' y' hQ =>
      simp only [pointCode, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hx, hb⟩ := h
      subst x'
      have hr := representative_spec W x ⟨.some x y hP, Affine.Point.xRep_some hP⟩
      have hp : (Affine.Point.some x y hP) = representative W x ∨
          (Affine.Point.some x y hP) = -(representative W x) :=
        Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep ((Affine.Point.xRep_some hP).trans hr.symm)
      have hq : (Affine.Point.some x y' hQ) = representative W x ∨
          (Affine.Point.some x y' hQ) = -(representative W x) :=
        Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep ((Affine.Point.xRep_some hQ).trans hr.symm)
      by_cases hpeq : (Affine.Point.some x y hP) = representative W x
      · have hqeq : (Affine.Point.some x y' hQ) = representative W x := by
          simpa [hpeq] using hb.symm
        exact hpeq.trans hqeq.symm
      · have hqne : (Affine.Point.some x y' hQ) ≠ representative W x := by
          simpa [hpeq] using hb.symm
        exact (hp.resolve_left hpeq).trans (hq.resolve_left hqne).symm

theorem point_count [Finite F] :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let _ : Finite W.Point := Finite.of_injective (pointCode W) (pointCode_injective W)
  let _ : Nonempty W.Point := ⟨.zero⟩
  let _ : Fintype F := Fintype.ofFinite F
  refine ⟨Nat.card_pos, ?_⟩
  have h := Nat.card_le_card_of_injective (pointCode W) (pointCode_injective W)
  have hc : Nat.card (Option (F × Bool)) = 2 * Nat.card F + 1 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_bool]
    omega
  exact h.trans_eq hc

section Local

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (E : WeierstrassCurve K)

theorem local_bound (hq : 2 ≤ residueCard R) (k : ℕ) :
    (E.localEulerFactor R (residueCard R ^ k)).natAbs ≤ residueCard R ^ (2 * k) := by
  rw [local_primePower R E (by omega : 1 < residueCard R)]
  by_cases hg : (E.minimal R).HasGoodReduction R
  · rw [good_series R E hg]
    let _ : Finite (IsLocalRing.ResidueField R) :=
      Nat.finite_of_card_ne_zero (by change residueCard R ≠ 0; omega)
    have h := point_count ((E.minimal R).reduction R).toAffine
    exact goodCoeff_bound_from_point_count hq h.1 h.2 k
  · by_cases hs : (E.minimal R).HasSplitMultiplicativeReduction R
    · rw [split_series R E hg hs]
      exact badCoeff_bound_primePower hq (by decide) k
    · by_cases hm : (E.minimal R).HasMultiplicativeReduction R
      · rw [nonsplit_series R E hg hs hm]
        exact badCoeff_bound_primePower hq (by decide) k
      · rw [additive_series R E hg hs hm]
        exact badCoeff_bound_primePower hq (by decide) k

end Local
end ATK.BSDEulerPointCount

#print axioms ATK.BSDEulerPointCount.point_count
#print axioms ATK.BSDEulerPointCount.local_bound
