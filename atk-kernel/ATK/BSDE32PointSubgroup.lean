import ATK.BSDE32PointTranslation

namespace ATK.BSDE32PointSubgroup

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open ATK.BSDE32PointTranslation ATK.BSDE32TamagawaCosets
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
noncomputable section
local instance : DecidableEq ℚ_[2] := Classical.decEq _

private theorem eq_v_of_eq_norm {x y : ℚ_[2]} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ‖x‖ = ‖y‖) : x.valuation = y.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy] at h
  have hh := (zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)) h
  omega

private theorem v_eq_zero_of_norm_one {x : ℚ_[2]} (h : ‖x‖ = 1) : x.valuation = 0 := by
  have hn : x ≠ 0 := by
    intro e
    simp [e] at h
  have hh := eq_v_of_eq_norm hn (one_ne_zero (α := ℚ_[2])) (by simpa using h)
  simpa using hh

private theorem n_add_of_lt {x y : ℚ_[2]} (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  apply le_antisymm
  · simpa [max_eq_left h.le] using Padic.nonarchimedean x y
  · have hh := Padic.nonarchimedean (x+y) (-y)
    rw [add_neg_cancel_right, norm_neg, le_max_iff] at hh
    exact hh.resolve_right (not_le_of_gt h)

private theorem curve_eq {x y : ℚ_[2]} (h : curve.Nonsingular x y) : y^2 = x^3-x := by
  simpa [equation_iff, curve, ATK.L4Base.E32, ATK.CongruentCurve.E,
    WeierstrassCurve.baseChange, sub_eq_add_neg] using h.1

theorem even_x_sub_one_of_nonunit {x y : ℚ_[2]} (h : curve.Nonsingular x y)
    (hn : ‖x‖ ≠ 1) : (x-1).valuation % 2 = 0 := by
  rcases lt_or_gt_of_ne hn with hl | hg
  · have hv := n_add_of_lt (show ‖x‖ < ‖(-1 : ℚ_[2])‖ by simpa using hl)
    have hz : (x-1).valuation = 0 := v_eq_zero_of_norm_one
      (by simpa [sub_eq_add_neg, add_comm] using hv)
    rw [hz]
    decide
  · have hx : x ≠ 0 := by intro e; norm_num [e] at hg
    have hm : x-1 ≠ 0 := by intro e; exact hn (by rw [sub_eq_zero.mp e, norm_one])
    have hp : x+1 ≠ 0 := by
      intro e
      exact hn (by rw [eq_neg_of_add_eq_zero_left e]; simp)
    have hnm : ‖x-1‖ = ‖x‖ := by
      simpa [sub_eq_add_neg] using n_add_of_lt
        (show ‖(-1 : ℚ_[2])‖ < ‖x‖ by simpa using hg)
    have hnp : ‖x+1‖ = ‖x‖ := n_add_of_lt (by simpa using hg)
    have hv1 := eq_v_of_eq_norm hm hx hnm
    have hv2 := eq_v_of_eq_norm hp hx hnp
    have he : y^2 = x*(x-1)*(x+1) := by rw [curve_eq h]; ring
    have hval := congrArg Padic.valuation he
    rw [Padic.valuation_pow, Padic.valuation_mul (mul_ne_zero hx hm) hp,
      Padic.valuation_mul hx hm, hv1, hv2] at hval
    norm_num at hval
    rw [hv1]
    omega

private theorem ord_two : (2 : ℚ_[2]).valuation = 1 := by
  have z := Padic.valuation_p (p := 2)
  norm_num at z ⊢

theorem odd_x_sub_one_of_unit {x y : ℚ_[2]} (h : curve.Nonsingular x y)
    (hn : ‖x‖ = 1) (hx : x ≠ 1) : (x-1).valuation % 2 = 1 := by
  by_cases he : x = -1
  · rw [he, show (-1 : ℚ_[2])-1 = -2 by ring]
    have hv := eq_v_of_eq_norm (x := (-2 : ℚ_[2])) (y := 2)
      (by norm_num) (by norm_num) (by simp)
    rw [hv, ord_two]
    decide
  have hm : x-1 ≠ 0 := sub_ne_zero.mpr hx
  have hp : x+1 ≠ 0 := fun e => he (eq_neg_of_add_eq_zero_left e)
  have h0 : x ≠ 0 := by intro e; simp [e] at hn
  have hv0 := v_eq_zero_of_norm_one hn
  have hh : y^2 = x*(x-1)*(x+1) := by rw [curve_eq h]; ring
  have hv := congrArg Padic.valuation hh
  rw [Padic.valuation_pow, Padic.valuation_mul (mul_ne_zero h0 hm) hp,
    Padic.valuation_mul h0 hm, hv0, zero_add] at hv
  norm_num at hv
  obtain ⟨a,ha⟩ := unit_x_coordinate_is_odd hn
  have hn2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have ha1 : x-1 = 2 * (a : ℚ_[2]) := by linear_combination ha
  have ha2 : x+1 = 2 * ((a : ℚ_[2])+1) := by linear_combination ha
  have unit_v {b : ℤ_[2]} (hu : b ∉ IsLocalRing.maximalIdeal ℤ_[2]) :
      (b : ℚ_[2]).valuation = 0 := by
    apply v_eq_zero_of_norm_one
    apply PadicInt.isUnit_iff.mp
    simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hu
  rcases one_of_consecutive_mem_maximalIdeal a with ⟨_,hu⟩ | ⟨hu,_⟩
  · have hu' := unit_v hu
    rw [PadicInt.coe_add, PadicInt.coe_one] at hu'
    have hne : (a : ℚ_[2])+1 ≠ 0 := by
      intro hz
      exact hp (by rw [ha2,hz,mul_zero])
    rw [ha2, Padic.valuation_mul hn2 hne, ord_two, hu'] at hv
    omega
  · have hu' := unit_v hu
    have hne : (a : ℚ_[2]) ≠ 0 := by
      intro hz
      exact hm (by rw [ha1,hz,mul_zero])
    rw [ha1, Padic.valuation_mul hn2 hne, ord_two, hu']
    decide

/-- Evaluate the intersection cubic at x = 1. This covers secants and tangents. -/
theorem three_x_minus_one_product_square {x₁ x₂ y₁ y₂ : ℚ_[2]}
    (h₁ : curve.Nonsingular x₁ y₁) (h₂ : curve.Nonsingular x₂ y₂)
    (hn : ¬(x₁ = x₂ ∧ y₁ = curve.negY x₂ y₂)) :
    let ℓ := curve.slope x₁ x₂ y₁ y₂
    (x₁-1)*(x₂-1)*(curve.addX x₁ x₂ ℓ-1) = (y₁ + ℓ*(1-x₁))^2 := by
  let ℓ := curve.slope x₁ x₂ y₁ y₂
  have he := congrArg (Polynomial.eval (1 : ℚ_[2])) (addPolynomial_slope h₁.1 h₂.1 hn)
  change (curve.addPolynomial x₁ y₁ ℓ).eval 1 = _ at he
  rw [addPolynomial_eq] at he
  simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at he
  change _ = -((1-x₁)*(1-x₂)*(1-curve.addX x₁ x₂ ℓ)) at he
  change (x₁-1)*(x₂-1)*(curve.addX x₁ x₂ ℓ-1) = (y₁ + ℓ*(1-x₁))^2
  simp [Cubic.toPoly, curve, ATK.L4Base.E32, ATK.CongruentCurve.E,
    WeierstrassCurve.baseChange] at he ⊢
  linear_combination -he

private theorem neg_mem_nonunitX {P : curve.Point} (h : P ∈ nonunitX) :
    -P ∈ nonunitX := by
  rcases h with h | h
  · left; simp [h]
  · right; simpa only [Point.xRep_neg] using h

theorem add_mem_nonunitX {P Q : curve.Point} (hP : P ∈ nonunitX) (hQ : Q ∈ nonunitX) :
    P+Q ∈ nonunitX := by
  have hT : P+Q ≠ T := by
    intro h
    have e : Q = -(P+T) := by
      apply eq_neg_of_add_eq_zero_left
      calc
        Q+(P+T) = (P+Q)+T := by abel
        _ = 0 := by rw [h,T_add_T]
    have hg : P+T ∈ nonunitX := by
      have j := neg_mem_nonunitX hQ
      rw [e, neg_neg] at j
      exact j
    exact translate_exits_nonunitX P hP hg
  cases P with
  | zero =>
    change (0 : curve.Point)+Q ∈ nonunitX
    simpa using hQ
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change Point.some x₁ y₁ h₁ + (0 : curve.Point) ∈ nonunitX
      simpa using hP
    | some x₂ y₂ h₂ =>
      have normP : ‖x₁‖ ≠ 1 := by
        rcases hP with e|e
        · exact (Point.some_ne_zero h₁ e).elim
        · simpa only [Point.xRep_some, Matrix.cons_val_zero] using e
      have normQ : ‖x₂‖ ≠ 1 := by
        rcases hQ with e|e
        · exact (Point.some_ne_zero h₂ e).elim
        · simpa only [Point.xRep_some, Matrix.cons_val_zero] using e
      by_cases hn : x₁ = x₂ ∧ y₁ = curve.negY x₂ y₂
      · exact Or.inl (Point.add_of_Y_eq hn.1 hn.2)
      · let z := curve.addX x₁ x₂ (curve.slope x₁ x₂ y₁ y₂)
        let w := curve.addY x₁ x₂ y₁ (curve.slope x₁ x₂ y₁ y₂)
        have hS : curve.Nonsingular z w := nonsingular_add h₁ h₂ hn
        have hAdd : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some z w hS :=
          Point.add_some hn
        have hz : z ≠ 1 := by
          intro e
          apply hT
          rw [hAdd]
          have eX : (Point.some z w hS).xRep = T.xRep := by
            simp [Point.xRep_some, T, e]
          rcases Point.xRep_eq_xRep_iff.mp eX with same | opp
          · exact same
          · exact opp.trans (neg_eq_of_add_eq_zero_left T_add_T)
        have hx1 : x₁ ≠ 1 := fun e => normP (by rw [e,norm_one])
        have hx2 : x₂ ≠ 1 := fun e => normQ (by rw [e,norm_one])
        have he := three_x_minus_one_product_square h₁ h₂ hn
        change (x₁-1)*(x₂-1)*(z-1) = _ at he
        have hv := congrArg Padic.valuation he
        rw [Padic.valuation_mul (mul_ne_zero (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hx2))
          (sub_ne_zero.mpr hz), Padic.valuation_mul (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hx2),
          Padic.valuation_pow] at hv
        norm_num at hv
        rw [hAdd]
        right
        simp only [Point.xRep_some, Matrix.cons_val_zero]
        intro hnorm
        have hv1 := even_x_sub_one_of_nonunit h₁ normP
        have hv2 := even_x_sub_one_of_nonunit h₂ normQ
        have hv3 := odd_x_sub_one_of_unit hS hnorm hz
        omega

def smoothSubgroup : AddSubgroup curve.Point where
  carrier := nonunitX
  zero_mem' := Or.inl rfl
  add_mem' := add_mem_nonunitX
  neg_mem' := neg_mem_nonunitX

theorem explicit_closure_eq_smoothSubgroup :
    AddSubgroup.closure nonunitX = smoothSubgroup := by
  apply le_antisymm
  · exact (AddSubgroup.closure_le _).mpr (fun _ h => h)
  · exact fun _ h => AddSubgroup.subset_closure h

theorem explicit_closure_index_eq_two :
    (AddSubgroup.closure nonunitX).index = 2 := by
  rw [explicit_closure_eq_smoothSubgroup]
  exact index_two_of_translate _ T T_not_nonunitX translate_enters_nonunitX

end
end ATK.BSDE32PointSubgroup

#print axioms ATK.BSDE32PointSubgroup.even_x_sub_one_of_nonunit
#print axioms ATK.BSDE32PointSubgroup.odd_x_sub_one_of_unit
#print axioms ATK.BSDE32PointSubgroup.three_x_minus_one_product_square
#print axioms ATK.BSDE32PointSubgroup.add_mem_nonunitX
#print axioms ATK.BSDE32PointSubgroup.explicit_closure_eq_smoothSubgroup
#print axioms ATK.BSDE32PointSubgroup.explicit_closure_index_eq_two
