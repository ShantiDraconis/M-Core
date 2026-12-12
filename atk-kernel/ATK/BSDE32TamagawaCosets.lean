import ATK.BSDE32OddReduction
import Mathlib.NumberTheory.Padics.RingHoms

namespace ATK.BSDE32TamagawaCosets

theorem index_two_of_translate {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (T : G) (outside : T ∉ H)
    (cover : ∀ P : G, P ∉ H → P + T ∈ H) :
    H.index = 2 := by
  let q := QuotientAddGroup.mk' H
  have hn : q (-T) ≠ 0 := by
    intro h
    have ht : -T ∈ H := (QuotientAddGroup.eq_zero_iff (-T)).mp h
    exact outside (by simpa using H.neg_mem ht)
  let f : Bool → G ⧸ H := fun b => if b then q (-T) else 0
  have hfi : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp_all [f]
  have hfs : Function.Surjective f := by
    intro X
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective X
    by_cases hp : P ∈ H
    · exact ⟨false, (QuotientAddGroup.eq_zero_iff P).mpr hp |>.symm⟩
    · refine ⟨true, ?_⟩
      change (QuotientAddGroup.mk (-T) : G ⧸ H) = QuotientAddGroup.mk P
      apply QuotientAddGroup.eq.mpr
      simpa [add_comm] using cover P hp
  change Nat.card (G ⧸ H) = 2
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hfi,hfs⟩)]
  simp [Nat.card_eq_fintype_card]

theorem one_of_consecutive_mem_maximalIdeal (a : ℤ_[2]) :
    (a ∈ IsLocalRing.maximalIdeal ℤ_[2] ∧ a+1 ∉ IsLocalRing.maximalIdeal ℤ_[2]) ∨
    (a ∉ IsLocalRing.maximalIdeal ℤ_[2] ∧ a+1 ∈ IsLocalRing.maximalIdeal ℤ_[2]) := by
  rw [← PadicInt.ker_toZMod]
  simp only [RingHom.mem_ker, map_add, map_one]
  have h : ∀ z : ZMod 2, (z = 0 ∧ z + 1 ≠ 0) ∨ (z ≠ 0 ∧ z + 1 = 0) := by decide
  exact h (PadicInt.toZMod a)

theorem secant_quotient_odd (a : ℚ_[2]) (ha : a ≠ 0) :
    ((1 + 2*a)+1) / ((1+2*a)-1) = (a+1)/a := by
  field_simp
  ring

open WeierstrassCurve IsDiscreteValuationRing

/-- The exact local M-Core index is two once the two geometric facts are proved. -/
theorem tamagawaLocal_of_two_cosets
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [DecidableEq K]
    (W : WeierstrassCurve K) [((W.minimal R).IsElliptic)]
    (T : (W.minimal R).toAffine.Point)
    (outside : T ∉ AddSubgroup.closure (ATK.BSDRefinada.pontosE0 R W))
    (translate : ∀ P, P ∉ ATK.BSDRefinada.pontosE0 R W →
      P+T ∈ ATK.BSDRefinada.pontosE0 R W) :
    ATK.BSDRefinada.tamagawaLocal R W = 2 := by
  apply index_two_of_translate _ T outside
  intro P hP
  apply AddSubgroup.subset_closure
  exact translate P (fun hp => hP (AddSubgroup.subset_closure hp))

open ATK.BSDRefinada ATK.BSDInvariantes ATK.L4Base ATK.BSDE32OddReduction

/-- The single local value, not a separate global computation, supplies the final factor
in the refined formula for this curve. -/
theorem refined_E32_iff_of_factor_two
    (h2 : fatorTamagawa E32 placeTwo = 2) :
    FormulaRefinada E32 ↔ Finite (sha E32) ∧ ∃ Lc : LFunctionContinued E32,
      coefLider Lc = ((periodo E32 * Nat.card (sha E32) / 8 : ℝ) : ℂ) := by
  rw [refined_E32_iff_factor_two, h2]
  push_cast
  ring_nf

end ATK.BSDE32TamagawaCosets

#print axioms ATK.BSDE32TamagawaCosets.index_two_of_translate
#print axioms ATK.BSDE32TamagawaCosets.one_of_consecutive_mem_maximalIdeal
#print axioms ATK.BSDE32TamagawaCosets.secant_quotient_odd
#print axioms ATK.BSDE32TamagawaCosets.tamagawaLocal_of_two_cosets

#print axioms ATK.BSDE32TamagawaCosets.refined_E32_iff_of_factor_two
