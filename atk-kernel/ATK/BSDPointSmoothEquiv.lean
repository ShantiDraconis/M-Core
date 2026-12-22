import ATK.BSDPointChangeEquiv
import ATK.BSDE32SmoothSet

namespace ATK.BSDPointSmoothEquiv
open WeierstrassCurve WeierstrassCurve.Affine IsDiscreteValuationRing IsLocalRing
open ATK.BSDPointChangeEquiv ATK.BSDE32SmoothSet

private theorem old_coordinates_surjective {R : Type*} [CommRing R] (D : VariableChange R)
    (a b : R) : ∃ x y : R, oldX D x = a ∧ oldY D x y = b := by
  let u : R := D.u
  let v : R := ((D.u⁻¹ : Rˣ) : R)
  have h : u*v = 1 := D.u.mul_inv
  have h₂ : u^2*v^2=1 := by rw [← mul_pow, h, one_pow]
  have h₃ : u^3*v^3=1 := by rw [← mul_pow, h, one_pow]
  let x := v^2*(a-D.r)
  let y := v^3*(b-u^2*D.s*x-D.t)
  refine ⟨x,y,?_,?_⟩
  · change u^2*(v^2*(a-D.r))+D.r=a
    rw [← mul_assoc, h₂, one_mul]
    ring
  · change u^3*(v^3*(b-u^2*D.s*x-D.t))+u^2*D.s*x+D.t=b
    rw [← mul_assoc, h₃, one_mul]
    ring

private theorem map_oldX {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (D : VariableChange R) (x : R) :
    algebraMap R K (oldX D x) = oldX (D.baseChange K) (algebraMap R K x) := by
  simp [oldX, VariableChange.baseChange, VariableChange.map, map_add, map_mul, map_pow]

private theorem map_oldY {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (D : VariableChange R) (x y : R) :
    algebraMap R K (oldY D x y) =
      oldY (D.baseChange K) (algebraMap R K x) (algebraMap R K y) := by
  simp [oldY, VariableChange.baseChange, VariableChange.map, map_add, map_mul, map_pow]

private theorem some_mem_smooth_iff
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsMinimal R W] {x y : K} (h : W.toAffine.Nonsingular x y) :
    Point.some x y h ∈ smoothAtMinimal R K W ↔
      ∀ a b : R, algebraMap R K a = x → algebraMap R K b = y →
        (W.reduction R).toAffine.Nonsingular (residue R a) (residue R b) := by
  constructor
  · intro H
    exact H x y h rfl
  · intro H q r h' he a b ha hb
    obtain ⟨rfl,rfl⟩ := Point.some.inj he
    exact H a b ha hb

theorem pointMap_mem_smooth_iff
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [DecidableEq K]
    (W : WeierstrassCurve K) (C : VariableChange K)
    [IsMinimal R W] [IsMinimal R (C • W)] (hne : W.Δ ≠ 0)
    (P : (C • W).toAffine.Point) :
    pointMap W C P ∈ smoothAtMinimal R K W ↔ P ∈ smoothAtMinimal R K (C • W) := by
  obtain ⟨D,hD,hr⟩ := ATK.BSDReductionSmoothTransport.nonsingular_residue_change_iff
    R K W (C • W) C rfl hne
  cases P with
  | zero =>
    have h0 (V : WeierstrassCurve K) [IsMinimal R V] :
        (0 : V.toAffine.Point) ∈ smoothAtMinimal R K V := by
      intro x y h he
      exact (Point.some_ne_zero h he.symm).elim
    exact iff_of_true (h0 W) (h0 (C • W))
  | some x y hs =>
    simp only [pointMap, some_mem_smooth_iff]
    constructor
    · intro h a b ha hb
      apply (hr a b).mpr
      apply h (oldX D a) (oldY D a b)
      · rw [map_oldX,hD,ha]
      · rw [map_oldY,hD,ha,hb]
    · intro h a b ha hb
      obtain ⟨v,w,e₁,e₂⟩ := old_coordinates_surjective D a b
      have ex : oldX C (algebraMap R K v) = oldX C x := by
        rw [← hD, ← map_oldX, e₁, ha, hD]
      have hx : algebraMap R K v = x := by
        apply mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero C.u))
        exact add_right_cancel ex
      have ey : oldY C x (algebraMap R K w) = oldY C x y := by
        rw [← hx, ← hD, ← map_oldY, e₂, hb, hD, hx]
      have hy : algebraMap R K w = y := by
        apply mul_left_cancel₀ (pow_ne_zero _ (Units.ne_zero C.u))
        exact add_right_cancel (add_right_cancel ey)
      have hh := (hr v w).mp (h v w hx hy)
      change (W.reduction R).toAffine.Nonsingular (residue R (oldX D v))
        (residue R (oldY D v w)) at hh
      rw [e₁,e₂] at hh
      exact hh

theorem pointAddEquiv_image_smooth
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [DecidableEq K]
    (W : WeierstrassCurve K) (C : VariableChange K)
    [IsMinimal R W] [IsMinimal R (C • W)] (hne : W.Δ ≠ 0) :
    (pointAddEquiv W C) '' smoothAtMinimal R K (C • W) = smoothAtMinimal R K W := by
  ext Q
  constructor
  · rintro ⟨P,hs,rfl⟩
    exact (pointMap_mem_smooth_iff R K W C hne P).mpr hs
  · intro hs
    obtain ⟨P,rfl⟩ := (pointAddEquiv W C).surjective Q
    exact ⟨P,(pointMap_mem_smooth_iff R K W C hne P).mp hs,rfl⟩


noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : DecidableEq ℚ_[2] := Classical.decEq _
local instance : IsMinimal ℤ_[2] (ATK.L4Base.E32.baseChange ℚ_[2]) :=
  ATK.BSDMinimalModelTransport.E32_isMinimal_at_two

set_option maxHeartbeats 1200000 in
/-- The exact M-Core definition of the local Tamagawa factor, over standard ℚ₂. -/
theorem tamagawaLocal_E32_Q2 :
    ATK.BSDRefinada.tamagawaLocal ℤ_[2] (ATK.L4Base.E32.baseChange ℚ_[2]) = 2 := by
  let W := ATK.L4Base.E32.baseChange ℚ_[2]
  let C := (W.exists_isMinimal ℤ_[2]).choose
  have hc : C • W = W.minimal ℤ_[2] := rfl
  have hne : W.Δ ≠ 0 := by
    change (ATK.L4Base.E32.baseChange ℚ_[2]).Δ ≠ 0
    rw [WeierstrassCurve.baseChange, map_Δ]
    norm_num [ATK.L4Base.E32, ATK.CongruentCurve.E,
      WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  let _ : IsMinimal ℤ_[2] (C • W) := hc.symm ▸ inferInstanceAs (IsMinimal ℤ_[2] (W.minimal ℤ_[2]))
  let e := pointAddEquiv W C
  let S := smoothAtMinimal ℤ_[2] ℚ_[2] (C • W)
  have hi : e '' S = smoothAtMinimal ℤ_[2] ℚ_[2] W :=
    pointAddEquiv_image_smooth ℤ_[2] ℚ_[2] W C hne
  have hm : (AddSubgroup.closure S).map e.toAddMonoidHom = AddSubgroup.closure (e '' S) := by
    apply le_antisymm
    · rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
      intro a ha
      exact AddSubgroup.subset_closure ⟨a,ha,rfl⟩
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨a,AddSubgroup.subset_closure ha,rfl⟩
  have hix := AddSubgroup.index_map_of_bijective (f := e.toAddMonoidHom)
    e.bijective (AddSubgroup.closure S)
  rw [hm,hi,explicit_smooth_reduction_index_two] at hix
  exact hix.symm

end

end ATK.BSDPointSmoothEquiv
#print axioms ATK.BSDPointSmoothEquiv.pointMap_mem_smooth_iff
#print axioms ATK.BSDPointSmoothEquiv.pointAddEquiv_image_smooth

#print axioms ATK.BSDPointSmoothEquiv.tamagawaLocal_E32_Q2
