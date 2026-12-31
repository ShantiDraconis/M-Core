import ATK.BSDEllipticValuationComplement20261230
import ATK.BSDEllipticReductionCollision20261230

import ATK.BSDEllipticTwoDivisible20261230
namespace ATK.BSDEllipticInfinityTranslate
open WeierstrassCurve WeierstrassCurve.Affine
open ATK.BSDEllipticValuationComplement
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation F Γ) (W : WeierstrassCurve F)

private theorem vmul {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a*b) ≤ 1 := by
  rw [map_mul]
  simpa using mul_le_mul' ha hb

private theorem vmul_lt {a b : F} (ha : v a ≤ 1) (hb : v b < 1) :
    v (a*b) < 1 := by
  rw [map_mul]
  exact (mul_le_mul' ha (le_refl (v b))).trans_lt (by simpa using hb)

private theorem vpow {a : F} (ha : v a ≤ 1) (n : ℕ) : v (a^n) ≤ 1 := by
  rw [v.map_pow]
  exact pow_le_one₀ zero_le ha

private theorem vnat (n : ℕ) : v (n:F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [Nat.cast_succ]
    exact v.map_add_le h (by simp)

/-- Exact leading term of translation out of the infinity chart, with both
affine residue coordinates retained. -/
theorem chart_translate_residue (hW : IntegralCoefficients v W)
    {t s u w : F} (ht : v t < 1) (htn : t ≠ 0)
    (hs : v s = v t ^ 3)
    (he : s = t^3 + s * chartTail W t s)
    (hu : v u ≤ 1) (hw : v w ≤ 1) :
    let d := t-u*s
    let f := 1+w*s
    let U := 2*w+W.a₁*u+W.a₃
    let V := 3*u^2+2*W.a₂*u+W.a₄-W.a₁*w
    let J := w^2+W.a₁*u*w-(W.a₂+2*u)*u^2+W.a₆
    let X := s*(U+t*V+s*J)/d^2
    let g := f*s/d^3
    v X < 1 ∧ v ((g-1)*U+g*(t*V+s*J)-W.a₁*X) < 1 ∧ d ≠ 0 := by
  dsimp only
  let d := t-u*s
  let f := 1+w*s
  let U := 2*w+W.a₁*u+W.a₃
  let V := 3*u^2+2*W.a₂*u+W.a₄-W.a₁*w
  let J := w^2+W.a₁*u*w-(W.a₂+2*u)*u^2+W.a₆
  let X := s*(U+t*V+s*J)/d^2
  let g := f*s/d^3
  change v X < 1 ∧ v ((g-1)*U+g*(t*V+s*J)-W.a₁*X) < 1 ∧ d ≠ 0
  have hp : 0 < v t := (v.pos_iff).2 htn
  have hsv : v s < 1 := by rw [hs]; exact pow_lt_one₀ zero_le ht (by decide)
  have hsn : v s ≠ 0 := by rw [hs]; exact pow_ne_zero _ hp.ne'
  have hUs : v (u*s) ≤ v t^3 := by
    rw [map_mul,hs]
    exact mul_le_of_le_one_left zero_le hu
  have hd : v d = v t := by
    unfold d
    exact v.map_sub_eq_of_lt_left (hUs.trans_lt (by simpa using pow_lt_pow_right_of_lt_one₀ hp ht (show 1<3 by decide)))
  have hdn : d ≠ 0 := (v.ne_zero_iff).1 (hd ▸ hp.ne')
  have hf : v f = 1 := v.map_one_add_of_lt (vmul_lt v hw hsv)
  have h2 : v (2:F) ≤ 1 := by exact_mod_cast vnat v 2
  have h3 : v (3:F) ≤ 1 := by exact_mod_cast vnat v 3
  have hU : v U ≤ 1 := v.map_add_le (v.map_add_le (vmul v h2 hw) (vmul v hW.a1 hu)) hW.a3
  have hV : v V ≤ 1 :=
    v.map_sub_le (v.map_add_le (v.map_add_le (vmul v h3 (vpow v hu 2))
      (vmul v (vmul v h2 hW.a2) hu)) hW.a4) (vmul v hW.a1 hw)
  have hJ : v J ≤ 1 :=
    v.map_add_le (v.map_sub_le (v.map_add_le (vpow v hw 2) (vmul v (vmul v hW.a1 hu) hw))
      (vmul v (v.map_add_le hW.a2 (vmul v h2 hu)) (vpow v hu 2))) hW.a6
  have hts : v (t*V+s*J) < 1 := by
    apply v.map_add_lt
    · rw [mul_comm]; exact vmul_lt v hV ht
    · rw [mul_comm]; exact vmul_lt v hJ hsv
  have hnum : v (U+t*V+s*J) ≤ 1 := v.map_add_le (v.map_add_le hU (vmul v ht.le hV)) (vmul v hsv.le hJ)
  have hX : v X < 1 := by
    unfold X
    rw [v.map_div,v.map_mul,v.map_pow,hd,hs,div_lt_one₀ (pow_pos hp _)]
    exact (mul_le_of_le_one_right zero_le hnum).trans_lt
      (pow_lt_pow_right_of_lt_one₀ hp ht (show 2<3 by decide))
  have hD3 : v (t^3-d^3) < v t^3 := by
    have heq : t^3-d^3 = (u*s)*(t^2+t*d+d^2) := by unfold d; ring
    rw [heq,map_mul]
    have hl : v (t^2+t*d+d^2) < 1 := by
      apply v.map_add_lt
      · apply v.map_add_lt
        · rw [v.map_pow]; exact pow_lt_one₀ zero_le ht (by decide)
        · rw [v.map_mul,hd]; exact mul_lt_one_of_nonneg_of_lt_one_right ht.le zero_le ht
      · rw [v.map_pow,hd]; exact pow_lt_one₀ zero_le ht (by decide)
    exact (mul_le_mul' hUs (le_refl _)).trans_lt
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hl (pow_pos hp _))
  have hS3 : v (s-t^3) < v t^3 := by
    rw [← hs]
    exact local_chart_residual_lt v W hW ht hsv hsn he
  have hws2 : v (w*s^2) < v t^3 := by
    rw [map_mul,v.map_pow,hs]
    exact (mul_le_of_le_one_left zero_le hw).trans_lt (by rw [← pow_mul]; exact pow_lt_pow_right_of_lt_one₀ hp ht (show 3<3*2 by decide))
  have hgnum : v (f*s-d^3) < v t^3 := by
    have heq : f*s-d^3 = (s-t^3)+w*s^2+(t^3-d^3) := by unfold f; ring
    rw [heq]
    exact v.map_add_lt (v.map_add_lt hS3 hws2) hD3
  have hg : v (g-1) < 1 := by
    have heq : g-1 = (f*s-d^3)/d^3 := by unfold g; field_simp
    rw [heq,v.map_div,v.map_pow,hd,div_lt_one₀ (pow_pos hp _)]
    exact hgnum
  have hgval : v g = 1 := by
    unfold g
    rw [v.map_div,v.map_mul,hf,one_mul,hs,v.map_pow,hd,div_self (pow_ne_zero _ hp.ne')]
  exact ⟨hX, v.map_sub_lt (v.map_add_lt (by rw [mul_comm]; exact vmul_lt v hU hg)
    (vmul_lt v hgval.le hts)) (vmul_lt v hW.a1 hX), hdn⟩


/-- Translation by an actual integral affine point carries an infinity-chart
point to an actual affine point with the same two residue coordinates as
the integral point.  No extension of the group law to dual numbers is assumed. -/
theorem infinity_add_integral_residue [DecidableEq F] (hW : IntegralCoefficients v W)
    {x y u w : F} (hP : W.toAffine.Nonsingular x y) (hQ : W.toAffine.Nonsingular u w)
    (hx : 1 < v x) (hu : v u ≤ 1) (hw : v w ≤ 1) :
    ∃ (X Y : F) (h : W.toAffine.Nonsingular X Y),
      (Point.some x y hP + Point.some u w hQ) = Point.some X Y h ∧
      v (X-u) < 1 ∧ v (Y-w) < 1 := by
  let t := -x/y
  let s := -1/y
  have hY : 1 < v y := hx.trans (nonintegral_balance v W hW hP.1 hx).1
  have hy : y ≠ 0 := (v.pos_iff).1 (zero_lt_one.trans hY)
  have hxn : x ≠ 0 := (v.pos_iff).1 (zero_lt_one.trans hx)
  have htn : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hxn) hy
  have hsn : s ≠ 0 := div_ne_zero (by norm_num) hy
  have hchart := infinity_chart_valuations v W hW hP.1 hx
  have he : s = t^3 + s*chartTail W t s := local_chart_exact W hP.1 hy
  let d := t-u*s
  let f := 1+w*s
  let U := 2*w+W.a₁*u+W.a₃
  let V := 3*u^2+2*W.a₂*u+W.a₄-W.a₁*w
  let J := w^2+W.a₁*u*w-(W.a₂+2*u)*u^2+W.a₆
  let X := s*(U+t*V+s*J)/d^2
  let g := f*s/d^3
  have hv : v X < 1 ∧ v ((g-1)*U+g*(t*V+s*J)-W.a₁*X) < 1 ∧ d ≠ 0 :=
    chart_translate_residue v W hW hchart.1 htn hchart.2.2.2 he hu hw
  have hux : u ≠ x := fun h => (not_lt_of_ge hu) (h ▸ hx)
  let l := W.toAffine.slope u x w y
  have hxe : x = t/s := by unfold t s; field_simp
  have hye : y = -1/s := by unfold s; field_simp
  have hl : l = -f/d := by
    unfold l
    rw [W.toAffine.slope_of_X_ne hux, hxe, hye]
    have hden : u-t/s = -d/s := by unfold d; field_simp; ring
    have hnum : w - -1/s = f/s := by unfold f; field_simp; ring
    rw [hden,hnum]
    field_simp [hsn, hv.2.2]
    <;> ring
  let XR := W.toAffine.addX u x l
  let YR := W.toAffine.addY u x w l
  have hX : XR-u = X := by
    change l^2+W.a₁*l-W.a₂-u-x-u = X
    rw [hl,hxe]
    unfold X f U V J
    field_simp [hsn, hv.2.2]
    unfold d
    unfold chartTail at he
    linear_combination he
  have hZ : (f/d)*X = g*(U+t*V+s*J) := by
    unfold X g
    field_simp [hv.2.2]
    <;> ring
  have hY' : YR-w = (g-1)*U+g*(t*V+s*J)-W.a₁*X := by
    unfold YR Affine.addY Affine.negY Affine.negAddY
    change -(l*(XR-u)+w)-W.a₁*XR-W.a₃-w = _
    rw [hl,hX]
    have hXR : XR = X+u := by linear_combination hX
    rw [hXR]
    have hh : -(-f/d*X+w)=f/d*X-w := by ring
    rw [hh,hZ]
    unfold U
    ring
  rw [add_comm, Point.add_of_X_ne hux]
  exact ⟨XR,YR,_,rfl,by rw [hX]; exact hv.1,by rw [hY']; exact hv.2.1⟩


/-- The infinity fibre as a predicate of actual group points; the affine
branch retains its x-coordinate and its original nonsingularity proof. -/
def InfinityClass {E : Affine F} : E.Point → Prop
  | 0 => True
  | .some x _ _ => 1 < v x

/-- The infinity fibre is closed under subtraction, using an actual auxiliary
integral point over the algebraically closed field.  This proof avoids a
formal-group-law assumption and transport through an unconstructed model. -/
theorem infinity_sub_closed [CharZero F] [IsAlgClosed F] [DecidableEq F]
    {E : Affine v.valuationSubring} (hD : v (E.Δ : F) = 1)
    (P Q : (E.map v.valuationSubring.subtype).Point)
    (hP : InfinityClass v P) (hQ : InfinityClass v Q) :
    InfinityClass v (P-Q) := by
  let C := E.map v.valuationSubring.subtype
  have hW : IntegralCoefficients v C :=
    ⟨E.a₁.property,E.a₂.property,E.a₃.property,E.a₄.property,E.a₆.property⟩
  have hDne : C.Δ ≠ 0 := by
    rw [show C.Δ = (E.Δ:F) by exact E.map_Δ v.valuationSubring.subtype]
    intro h0
    rw [h0,map_zero] at hD
    exact zero_ne_one hD
  letI : C.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hDne⟩
  obtain ⟨w,hR⟩ := ATK.BSDEllipticTwoDivisible.exists_affine_point C 0
  have hw : v w ≤ 1 := (integral_coordinate_iff v C hW hR.1).mp (by simp)
  let R : C.Point := Point.some 0 w hR
  cases P with
  | zero =>
    rw [← Point.zero_def,zero_sub]
    cases Q with
    | zero => rw [← Point.zero_def, neg_zero]; trivial
    | some x y h =>
      rw [Point.neg_some]
      exact hQ
  | some x y hp =>
    cases Q with
    | zero => rw [← Point.zero_def,sub_zero]; exact hP
    | some u z hq =>
      change 1 < v x at hP
      change 1 < v u at hQ
      obtain ⟨X,Y,hx,hxEq,hX,hY⟩ :=
        infinity_add_integral_residue v C hW hp hR hP (by simp) hw
      obtain ⟨U,V,hu,huEq,hU,hV⟩ :=
        infinity_add_integral_residue v C hW hq hR hQ (by simp) hw
      have hxi : v X ≤ 1 := by simpa using hX.le
      have hui : v U ≤ 1 := by simpa using hU.le
      have hyi : v Y ≤ 1 := by
        have h := v.map_add_le hY.le hw
        simpa only [sub_add_cancel] using h
      have hvi : v V ≤ 1 := by
        have h := v.map_add_le hV.le hw
        simpa only [sub_add_cancel] using h
      let X0 : v.valuationSubring := ⟨X,hxi⟩
      let Y0 : v.valuationSubring := ⟨Y,hyi⟩
      let U0 : v.valuationSubring := ⟨U,hui⟩
      let V0 : v.valuationSubring := ⟨V,hvi⟩
      have hdx : v (X-U) < 1 := by
        have hh := v.map_sub_lt hX hU
        simpa only [sub_zero] using hh
      have hdy : v (Y-V) < 1 := by
        have hh := v.map_sub_lt hY hV
        rwa [show (Y-w)-(V-w)=Y-V by ring] at hh
      have heqx := (ATK.BSDEllipticReductionCollision.residue_eq_iff_difference_small v X0 U0).2 hdx
      have heqy := (ATK.BSDEllipticReductionCollision.residue_eq_iff_difference_small v Y0 V0).2 hdy
      have hEq : Point.some x y hp - Point.some u z hq = Point.some X Y hx - Point.some U V hu := by
        rw [← hxEq, ← huEq]
        abel
      rw [hEq]
      by_cases hSame : Point.some X Y hx = Point.some U V hu
      · rw [hSame,sub_self]
        trivial
      · obtain ⟨a,b,hab,hsub,ha⟩ :=
          ATK.BSDEllipticReductionCollision.collision_good_model v hD
            (x₁:=X0) (x₂:=U0) (y₁:=Y0) (y₂:=V0) hx hu heqx heqy hSame
        rw [hsub]
        exact ha

end ATK.BSDEllipticInfinityTranslate

#print axioms ATK.BSDEllipticInfinityTranslate.chart_translate_residue
#print axioms ATK.BSDEllipticInfinityTranslate.infinity_add_integral_residue
#print axioms ATK.BSDEllipticInfinityTranslate.infinity_sub_closed
