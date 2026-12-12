import ATK.BSDE32TamagawaCosets

namespace ATK.BSDE32PointTranslation

open WeierstrassCurve WeierstrassCurve.Affine
open ATK.BSDE32TamagawaCosets

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
noncomputable section
local instance : DecidableEq ℚ_[2] := Classical.decEq _


noncomputable abbrev curve : WeierstrassCurve.Affine ℚ_[2] :=
  (ATK.L4Base.E32.baseChange ℚ_[2]).toAffine

private theorem nonsingular_T : curve.Nonsingular 1 0 := by
  rw [nonsingular_iff', equation_iff]
  norm_num [curve, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]

noncomputable def T : curve.Point := Point.some 1 0 nonsingular_T

theorem T_add_T : T + T = 0 := by
  apply Point.add_self_of_Y_eq
  simp [negY, curve, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]

theorem translate_xRep {x y : ℚ_[2]} (h : curve.Nonsingular x y) (hx : x ≠ 1) :
    (Point.some x y h + T).xRep = ![(x+1)/(x-1), 1] := by
  rw [T, Point.xRep_add_of_X_ne h nonsingular_T hx]
  have he : y ^ 2 = x ^ 3 - x := by
    simpa [equation_iff, curve, ATK.L4Base.E32, ATK.CongruentCurve.E,
      WeierstrassCurve.baseChange, sub_eq_add_neg] using h.1
  congr 1
  simp [curve, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]
  rw [he]
  field_simp [sub_ne_zero.mpr hx]
  ring

theorem point_with_x_one_is_T {y : ℚ_[2]} (h : curve.Nonsingular 1 y) :
    Point.some 1 y h = T := by
  have he : y ^ 2 = 0 := by
    simpa [equation_iff, curve, ATK.L4Base.E32, ATK.CongruentCurve.E,
      WeierstrassCurve.baseChange] using h.1
  have hy : y = 0 := by simpa using he
  subst y
  rfl

private theorem norm_eq_one_iff_not_mem (a : ℤ_[2]) :
    ‖(a : ℚ_[2])‖ = 1 ↔ a ∉ IsLocalRing.maximalIdeal ℤ_[2] := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  exact (PadicInt.isUnit_iff (z := a)).symm

theorem quotient_coordinate_norm_ne_one (a : ℤ_[2]) (ha : a ≠ 0) :
    ‖((a : ℚ_[2]) + 1) / (a : ℚ_[2])‖ ≠ 1 := by
  have h := one_of_consecutive_mem_maximalIdeal a
  intro he
  rw [norm_div, div_eq_iff (norm_ne_zero_iff.mpr (PadicInt.coe_ne_zero.mpr ha)),
    one_mul, ← PadicInt.coe_one, ← PadicInt.coe_add] at he
  rcases h with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact ((norm_eq_one_iff_not_mem a).mp (he ▸ (norm_eq_one_iff_not_mem (a+1)).mpr h1)) h0
  · exact ((norm_eq_one_iff_not_mem (a+1)).mp (he.symm ▸ (norm_eq_one_iff_not_mem a).mpr h0)) h1

/-- An affine point whose x-coordinate is 1 modulo 2 translates to infinity, or
to an affine point whose x-coordinate has norm other than one. -/
theorem translate_odd_x {x y : ℚ_[2]} (h : curve.Nonsingular x y)
    (a : ℤ_[2]) (hx : x = 1 + 2 * (a : ℚ_[2])) :
    Point.some x y h + T = 0 ∨
      ∃ z : ℚ_[2], (Point.some x y h + T).xRep = ![z,1] ∧ ‖z‖ ≠ 1 := by
  by_cases ha : a = 0
  · left
    have hx1 : x = 1 := by simpa [ha] using hx
    revert h
    rw [hx1]
    intro h
    rw [point_with_x_one_is_T h, T_add_T]
  · right
    have hn : (a : ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.mpr ha
    have hx1 : x ≠ 1 := by
      rw [hx]
      intro e
      exact (mul_ne_zero (show (2 : ℚ_[2]) ≠ 0 by norm_num) hn) (by linear_combination e)
    refine ⟨((a : ℚ_[2])+1)/(a : ℚ_[2]), ?_, quotient_coordinate_norm_ne_one a ha⟩
    rw [translate_xRep h hx1, hx, secant_quotient_odd _ hn]

theorem unit_x_coordinate_is_odd {x : ℚ_[2]} (hx : ‖x‖ = 1) :
    ∃ a : ℤ_[2], x = 1 + 2 * (a : ℚ_[2]) := by
  let r := Padic.lift x hx.le
  have hn : r ∉ IsLocalRing.maximalIdeal ℤ_[2] :=
    (norm_eq_one_iff_not_mem r).mp (by simpa [r] using hx)
  have hz : PadicInt.toZMod r ≠ 0 := by
    intro h
    apply hn
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact h
  have hf : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have hm : r - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, hf _ hz, sub_self]
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  obtain ⟨a,ha⟩ := hm
  refine ⟨a, ?_⟩
  have hc := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) ha
  simp [r, PadicInt.coe_sub, PadicInt.coe_mul,
    PadicInt.coe_one] at hc
  change x - 1 = (2 : ℚ_[2]) * (a : ℚ_[2]) at hc
  linear_combination hc

/-- Infinity, or an affine point whose x-coordinate is not a 2-adic unit. -/
def nonunitX : Set curve.Point :=
  {P | P = 0 ∨ ‖P.xRep 0‖ ≠ 1}

theorem translate_enters_nonunitX (P : curve.Point) (hP : P ∉ nonunitX) :
    P + T ∈ nonunitX := by
  cases P with
  | zero => exact (hP (Or.inl rfl)).elim
  | some x y h =>
    have hx : ‖x‖ = 1 := by
      by_contra hn
      apply hP
      exact Or.inr (by simpa only [Point.xRep_some, Matrix.cons_val_zero] using hn)
    obtain ⟨a,ha⟩ := unit_x_coordinate_is_odd hx
    rcases translate_odd_x h a ha with ht | ⟨z,hz,hn⟩
    · exact Or.inl ht
    · exact Or.inr (by simpa only [hz, Matrix.cons_val_zero] using hn)

theorem T_not_nonunitX : T ∉ nonunitX := by
  rintro (h | h)
  · exact Point.some_ne_zero nonsingular_T h
  · apply h
    simp [T, Point.xRep_some]

private theorem norm_add_of_norm_lt {x y : ℚ_[2]} (hl : ‖y‖ < ‖x‖) :
    ‖x+y‖ = ‖x‖ := by
  apply le_antisymm
  · simpa [max_eq_left hl.le] using Padic.nonarchimedean x y
  · have h := Padic.nonarchimedean (x+y) (-y)
    rw [add_neg_cancel_right, norm_neg, le_max_iff] at h
    exact h.resolve_right (not_le_of_gt hl)

private theorem norm_quotient_eq_one_of_norm_ne_one {x : ℚ_[2]} (hx : ‖x‖ ≠ 1) :
    ‖(x+1)/(x-1)‖ = 1 := by
  have he : ‖x+1‖ = ‖x-1‖ := by
    rcases lt_or_gt_of_ne hx with h | h
    · have h₁ : ‖x+1‖ = 1 := by
        rw [add_comm]
        exact (norm_add_of_norm_lt (show ‖x‖ < ‖(1 : ℚ_[2])‖ by simpa using h)).trans norm_one
      have h₂ : ‖x-1‖ = 1 := by
        rw [sub_eq_add_neg, add_comm]
        exact (norm_add_of_norm_lt (show ‖x‖ < ‖(-1 : ℚ_[2])‖ by simpa using h)).trans (by simp)
      exact h₁.trans h₂.symm
    · have h₁ := norm_add_of_norm_lt (show ‖(1 : ℚ_[2])‖ < ‖x‖ by simpa using h)
      have h₂ := norm_add_of_norm_lt (show ‖(-1 : ℚ_[2])‖ < ‖x‖ by simpa using h)
      rw [sub_eq_add_neg]
      exact h₁.trans h₂.symm
  have hne : x-1 ≠ 0 := by
    intro hz
    exact hx (by rw [sub_eq_zero.mp hz, norm_one])
  rw [norm_div, he, div_self (norm_ne_zero_iff.mpr hne)]

theorem translate_exits_nonunitX (P : curve.Point) (hP : P ∈ nonunitX) :
    P + T ∉ nonunitX := by
  cases P with
  | zero =>
    change (0 : curve.Point) + T ∉ nonunitX
    simpa using T_not_nonunitX
  | some x y h =>
    have hn : ‖x‖ ≠ 1 := by
      rcases hP with hp | hp
      · exact (Point.some_ne_zero h hp).elim
      · simpa only [Point.xRep_some, Matrix.cons_val_zero] using hp
    have hx : x ≠ 1 := by
      intro he
      exact hn (by rw [he, norm_one])
    have hr := translate_xRep h hx
    rintro (hz | hz)
    · rw [hz, Point.xRep_zero] at hr
      have hf := congrFun hr (1 : Fin 2)
      simp at hf
    · apply hz
      rw [hr]
      simpa using norm_quotient_eq_one_of_norm_ne_one hn

theorem explicit_closure_index_le_two :
    (AddSubgroup.closure nonunitX).index ≤ 2 := by
  let H := AddSubgroup.closure nonunitX
  let f : Bool → curve.Point ⧸ H := fun b => if b then QuotientAddGroup.mk (-T) else 0
  have hsurj : Function.Surjective f := by
    intro Q
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective Q
    by_cases hp : P ∈ H
    · exact ⟨false, (QuotientAddGroup.eq_zero_iff P).mpr hp |>.symm⟩
    · refine ⟨true, ?_⟩
      change (QuotientAddGroup.mk (-T) : curve.Point ⧸ H) = QuotientAddGroup.mk P
      apply QuotientAddGroup.eq.mpr
      have ht := translate_enters_nonunitX P (fun p => hp (AddSubgroup.subset_closure p))
      simpa [add_comm] using (AddSubgroup.subset_closure ht : P+T ∈ H)
  change Nat.card (curve.Point ⧸ H) ≤ 2
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective f hsurj

end
end ATK.BSDE32PointTranslation

#print axioms ATK.BSDE32PointTranslation.T_add_T
#print axioms ATK.BSDE32PointTranslation.translate_xRep
#print axioms ATK.BSDE32PointTranslation.point_with_x_one_is_T
#print axioms ATK.BSDE32PointTranslation.quotient_coordinate_norm_ne_one
#print axioms ATK.BSDE32PointTranslation.translate_odd_x

#print axioms ATK.BSDE32PointTranslation.unit_x_coordinate_is_odd

#print axioms ATK.BSDE32PointTranslation.translate_enters_nonunitX
#print axioms ATK.BSDE32PointTranslation.T_not_nonunitX
#print axioms ATK.BSDE32PointTranslation.explicit_closure_index_le_two

#print axioms ATK.BSDE32PointTranslation.translate_exits_nonunitX
