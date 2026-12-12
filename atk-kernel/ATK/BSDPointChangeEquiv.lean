import ATK.BSDReductionSmoothTransport

namespace ATK.BSDPointChangeEquiv

open WeierstrassCurve WeierstrassCurve.Affine ATK.BSDReductionSmoothTransport
variable {F : Type*} [Field F]

abbrev oldX {R : Type*} [CommRing R] (C : VariableChange R) (x : R) : R := (C.u : R)^2*x+C.r
abbrev oldY {R : Type*} [CommRing R] (C : VariableChange R) (x y : R) : R :=
  (C.u : R)^3*y+(C.u : R)^2*C.s*x+C.t

private theorem oldX_inj (C : VariableChange F) : Function.Injective (oldX C) := by
  intro x z h
  exact mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero C.u)) (add_right_cancel h)

private theorem oldY_inj (C : VariableChange F) (x : F) : Function.Injective (oldY C x) := by
  intro y z h
  exact mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero C.u))
    (add_right_cancel (add_right_cancel h))

theorem coordinates_negY (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    oldY C x ((C • W).toAffine.negY x y) =
      W.toAffine.negY (oldX C x) (oldY C x y) := by
  simp only [oldX, oldY, negY, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp [Units.ne_zero C.u]
  ring

theorem coordinates_addX (W : WeierstrassCurve F) (C : VariableChange F) (x z l : F) :
    oldX C ((C • W).toAffine.addX x z l) =
      W.toAffine.addX (oldX C x) (oldX C z) (C.u*l+C.s) := by
  simp only [oldX, addX, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp [Units.ne_zero C.u]
  ring

theorem coordinates_addY (W : WeierstrassCurve F) (C : VariableChange F) (x z y l : F) :
    oldY C ((C • W).toAffine.addX x z l) ((C • W).toAffine.addY x z y l) =
      W.toAffine.addY (oldX C x) (oldX C z) (oldY C x y) (C.u*l+C.s) := by
  simp only [addY, coordinates_negY, coordinates_addX]
  congr 1
  simp only [negAddY]
  rw [← coordinates_addX]
  simp only [oldX, oldY]
  ring

variable [DecidableEq F]

theorem coordinates_slope (W : WeierstrassCurve F) (C : VariableChange F)
    {x z y t : F} (hP : (C • W).toAffine.Nonsingular x y)
    (hQ : (C • W).toAffine.Nonsingular z t)
    (hn : ¬(x = z ∧ y = (C • W).toAffine.negY z t)) :
    W.toAffine.slope (oldX C x) (oldX C z) (oldY C x y) (oldY C z t) =
      C.u * (C • W).toAffine.slope x z y t + C.s := by
  have hu := Units.ne_zero C.u
  by_cases hx : x = z
  · subst z
    have hy : y ≠ (C • W).toAffine.negY x t := fun h => hn ⟨rfl,h⟩
    have hyt : y = t := Y_eq_of_Y_ne hP.1 hQ.1 rfl hy
    subst t
    have hyo : oldY C x y ≠ W.toAffine.negY (oldX C x) (oldY C x y) := by
      rw [← coordinates_negY]
      exact fun e => hy (oldY_inj C x e)
    rw [slope_of_Y_ne rfl hyo, slope_of_Y_ne rfl hy, ← coordinates_negY]
    have hden : y - (C • W).toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
    have hscale : oldY C x y - oldY C x ((C • W).toAffine.negY x y) =
        (C.u : F)^3 * (y - (C • W).toAffine.negY x y) := by
      unfold oldY
      ring
    rw [hscale]
    let D := y - (C • W).toAffine.negY x y
    let N := 3*x^2+2*(C • W).toAffine.a₂*x+(C • W).toAffine.a₄-(C • W).toAffine.a₁*y
    have hNum : 3*(oldX C x)^2+2*W.toAffine.a₂*(oldX C x)+W.toAffine.a₄-
        W.toAffine.a₁*(oldY C x y) = (C.u : F)^4*N+C.s*(C.u : F)^3*D := by
      simp only [D, N, oldX, oldY, negY, variableChange_def, Units.val_inv_eq_inv_val]
      field_simp [hu]
      ring
    rw [hNum]
    change ((C.u : F)^4 * N + C.s * (C.u : F)^3 * D) / ((C.u : F)^3 * D) =
      (C.u : F) * (N / D) + C.s
    have hD : D ≠ 0 := hden
    field_simp [hu, hD]
  · rw [slope_of_X_ne (fun e => hx (oldX_inj C e)), slope_of_X_ne hx]
    have hscale : oldX C x - oldX C z = (C.u : F)^2*(x-z) := by unfold oldX; ring
    rw [hscale]
    simp only [oldY]
    field_simp [hu, sub_ne_zero.mpr hx]
    ring

noncomputable def pointMap (W : WeierstrassCurve F) (C : VariableChange F) :
    (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some (oldX C x) (oldY C x y) ((nonsingular_change_iff W C x y).mp h)

theorem pointMap_add (W : WeierstrassCurve F) (C : VariableChange F)
    (P Q : (C • W).toAffine.Point) :
    pointMap W C (P+Q) = pointMap W C P + pointMap W C Q := by
  cases P with
  | zero => rfl
  | some x y hP =>
    cases Q with
    | zero => rfl
    | some z t hQ =>
      by_cases hn : x = z ∧ y = (C • W).toAffine.negY z t
      · obtain ⟨rfl, hy⟩ := hn
        have hy' : oldY C x y = W.toAffine.negY (oldX C x) (oldY C x t) := by
          rw [← coordinates_negY, hy]
        rw [Point.add_of_Y_eq rfl hy]
        change (0 : W.toAffine.Point) = Point.some _ _ _ + Point.some _ _ _
        rw [Point.add_of_Y_eq rfl hy']
      · have hn' : ¬(oldX C x = oldX C z ∧
            oldY C x y = W.toAffine.negY (oldX C z) (oldY C z t)) := by
          rintro ⟨hx, hy⟩
          have hx' := oldX_inj C hx
          subst z
          rw [← coordinates_negY] at hy
          exact hn ⟨rfl, oldY_inj C x hy⟩
        rw [Point.add_some hn]
        simp only [pointMap]
        rw [Point.add_some hn', Point.some.injEq,
          coordinates_slope W C hP hQ hn, coordinates_addX, coordinates_addY]
        exact ⟨rfl, rfl⟩

omit [DecidableEq F] in
theorem pointMap_bijective (W : WeierstrassCurve F) (C : VariableChange F) :
    Function.Bijective (pointMap W C) := by
  constructor
  · intro P Q h
    cases P <;> cases Q
    all_goals simp only [pointMap, Point.some.injEq, reduceCtorEq] at h
    · rfl
    · obtain ⟨hx,hy⟩ := h
      have hx' := oldX_inj C hx
      subst_vars
      exact (Point.some.injEq ..).mpr ⟨rfl, oldY_inj C _ hy⟩
  · rintro (_ | ⟨x,y,h⟩)
    · exact ⟨0,rfl⟩
    · let X := (x-C.r)/(C.u : F)^2
      let Y := (y-(C.u : F)^2*C.s*X-C.t)/(C.u : F)^3
      have hx : oldX C X = x := by
        simp only [oldX, X]
        field_simp [Units.ne_zero C.u]
        ring
      have hy : oldY C X Y = y := by
        simp only [oldY, Y]
        field_simp [Units.ne_zero C.u]
        ring
      have hn : (C • W).toAffine.Nonsingular X Y := by
        apply (nonsingular_change_iff W C X Y).mpr
        change W.toAffine.Nonsingular (oldX C X) (oldY C X Y)
        rwa [hx,hy]
      exact ⟨.some X Y hn, (Point.some.injEq ..).mpr ⟨hx,hy⟩⟩

noncomputable def pointAddEquiv (W : WeierstrassCurve F) (C : VariableChange F) :
    (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  { Equiv.ofBijective (pointMap W C) (pointMap_bijective W C) with
    map_add' := pointMap_add W C }

end ATK.BSDPointChangeEquiv
#print axioms ATK.BSDPointChangeEquiv.coordinates_negY
#print axioms ATK.BSDPointChangeEquiv.coordinates_addX
#print axioms ATK.BSDPointChangeEquiv.coordinates_addY
#print axioms ATK.BSDPointChangeEquiv.coordinates_slope
#print axioms ATK.BSDPointChangeEquiv.pointMap_add
#print axioms ATK.BSDPointChangeEquiv.pointMap_bijective
#print axioms ATK.BSDPointChangeEquiv.pointAddEquiv
