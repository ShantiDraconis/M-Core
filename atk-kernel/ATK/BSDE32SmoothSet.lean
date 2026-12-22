import ATK.BSDE32PointSubgroup
import ATK.BSDReductionSmoothTransport

namespace ATK.BSDE32SmoothSet

open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing IsDiscreteValuationRing
open ATK.BSDE32PointTranslation ATK.BSDE32PointSubgroup

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
noncomputable section
local instance : DecidableEq ℚ_[2] := Classical.decEq _
local instance : IsMinimal ℤ_[2] (ATK.L4Base.E32.baseChange ℚ_[2]) :=
  ATK.BSDMinimalModelTransport.E32_isMinimal_at_two

/-- Smooth reduction predicate with the chosen minimal equation supplied explicitly. -/
def smoothAtMinimal
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsMinimal R W] : Set W.toAffine.Point :=
  {P | ∀ (x y : K) (h : W.toAffine.Nonsingular x y), P = .some x y h →
    ∀ x' y' : R, algebraMap R K x' = x → algebraMap R K y' = y →
      (W.reduction R).toAffine.Nonsingular (residue R x') (residue R y')}

theorem chosen_smoothAtMinimal_eq
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [DecidableEq K]
    (W : WeierstrassCurve K) :
    smoothAtMinimal R K (W.minimal R) = ATK.BSDRefinada.pontosE0 R W := rfl

private abbrev W := ATK.L4Base.E32.baseChange ℚ_[2]

private theorem integral_model_eq :
    integralModel ℤ_[2] W = (⟨0,0,0,-1,0⟩ : WeierstrassCurve ℤ_[2]) := by
  apply WeierstrassCurve.ext <;> apply IsFractionRing.injective ℤ_[2] ℚ_[2]
  · rw [integralModel_a₁_eq]; simp [W, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]
  · rw [integralModel_a₂_eq]; simp [W, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]
  · rw [integralModel_a₃_eq]; simp [W, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]
  · rw [integralModel_a₄_eq]; simp [W, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]
  · rw [integralModel_a₆_eq]; simp [W, ATK.L4Base.E32, ATK.CongruentCurve.E, WeierstrassCurve.baseChange]

private theorem residue_nonsingular_iff (x y : ℤ_[2]) :
    (W.reduction ℤ_[2]).toAffine.Nonsingular (residue _ x) (residue _ y) ↔
      (⟨0,0,0,-1,0⟩ : WeierstrassCurve (ZMod 2)).toAffine.Nonsingular
        (PadicInt.toZMod x) (PadicInt.toZMod y) := by
  let f := (PadicInt.residueField (p := 2)).toRingHom
  have hm := (W.reduction ℤ_[2]).toAffine.map_nonsingular (f := f)
    (PadicInt.residueField (p := 2)).injective (residue _ x) (residue _ y)
  have he : (W.reduction ℤ_[2]).map f = (⟨0,0,0,-1,0⟩ : WeierstrassCurve (ZMod 2)) := by
    unfold reduction
    rw [integral_model_eq]
    ext <;> simp
  have hm' : (W.reduction ℤ_[2]).toAffine.Nonsingular (residue _ x) (residue _ y) ↔
      ((W.reduction ℤ_[2]).map f).toAffine.Nonsingular (f (residue _ x)) (f (residue _ y)) := hm.symm
  rw [he] at hm'
  exact hm' 

private theorem eq_affine {x y : ℚ_[2]} (h : curve.Nonsingular x y) : y^2 = x^3-x := by
  simpa [equation_iff, curve, W, ATK.L4Base.E32, ATK.CongruentCurve.E,
    WeierstrassCurve.baseChange, sub_eq_add_neg] using h.1

private theorem mod_equation {x y : ℚ_[2]} (h : curve.Nonsingular x y)
    {a b : ℤ_[2]} (ha : (a : ℚ_[2]) = x) (hb : (b : ℚ_[2]) = y) :
    (⟨0,0,0,-1,0⟩ : WeierstrassCurve (ZMod 2)).toAffine.Equation
      (PadicInt.toZMod a) (PadicInt.toZMod b) := by
  have he : b^2 = a^3 - a := by
    apply PadicInt.ext
    simpa [ha,hb] using eq_affine h
  have hmod := congrArg (PadicInt.toZMod (p:=2)) he
  rw [equation_iff]
  simpa [map_pow, map_sub, sub_eq_add_neg] using hmod

private theorem norm_lt_iff_mod_zero (a : ℤ_[2]) :
    ‖(a : ℚ_[2])‖ < 1 ↔ PadicInt.toZMod a = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
  exact PadicInt.mem_nonunits.symm

private theorem smooth_iff_nonunit_x {x y : ℚ_[2]} (h : curve.Nonsingular x y) :
    (∀ a b : ℤ_[2], (a : ℚ_[2]) = x → (b : ℚ_[2]) = y →
      (W.reduction ℤ_[2]).toAffine.Nonsingular (residue _ a) (residue _ b)) ↔ ‖x‖ ≠ 1 := by
  constructor
  · intro hs hx
    have hy : ‖y‖ ≤ 1 := by
      have hh := Padic.nonarchimedean (x^3) (-x)
      rw [norm_neg, norm_pow, hx, one_pow, max_self, ← sub_eq_add_neg, ← eq_affine h,
        norm_pow] at hh
      nlinarith [norm_nonneg y]
    let a := Padic.lift x hx.le
    let b := Padic.lift y hy
    have ha : (a : ℚ_[2]) = x := rfl
    have hb : (b : ℚ_[2]) = y := rfl
    have hn : PadicInt.toZMod a ≠ 0 := by
      intro h0
      have hh := (norm_lt_iff_mod_zero a).mpr h0
      rw [ha, hx] at hh
      exact (lt_irrefl 1) hh
    have hf : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have h₁ := hf _ hn
    have he := mod_equation h ha hb
    have h₂ : PadicInt.toZMod b = 0 := by
      have hE := he
      rw [h₁, equation_iff] at hE
      have hv : ∀ z : ZMod 2, z^2 = (1^3 + (-1)*1) → z = 0 := by decide
      exact hv _ (by simpa only [zero_mul, mul_zero, add_zero] using hE)
    exact (ATK.BSDReductionSmoothTransport.E32_specialFiber_singular he).mpr ⟨h₁,h₂⟩
      ((residue_nonsingular_iff a b).mp (hs a b ha hb))
  · intro hn a b ha hb
    have hlt : ‖(a : ℚ_[2])‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one a) (ha.symm ▸ hn)
    have h0 := (norm_lt_iff_mod_zero a).mp hlt
    have he := mod_equation h ha hb
    apply (residue_nonsingular_iff a b).mpr
    by_contra hs
    have hv := (ATK.BSDReductionSmoothTransport.E32_specialFiber_singular he).mp hs
    exact zero_ne_one (h0.symm.trans hv.1)

theorem explicit_smoothSet_eq :
    smoothAtMinimal ℤ_[2] ℚ_[2] W = nonunitX := by
  ext P
  cases P with
  | zero =>
    refine ⟨fun _ => Or.inl rfl, fun _ x y h he => ?_⟩
    exact (Point.some_ne_zero h he.symm).elim
  | some x y h =>
    have he : Point.some x y h ∈ smoothAtMinimal ℤ_[2] ℚ_[2] W ↔
        ∀ a b : ℤ_[2], (a : ℚ_[2]) = x → (b : ℚ_[2]) = y →
          (W.reduction ℤ_[2]).toAffine.Nonsingular (residue _ a) (residue _ b) := by
      constructor
      · intro hh
        exact hh x y h rfl
      · intro hh q r hp he a b ha hb
        obtain ⟨rfl,rfl⟩ := Point.some.inj he
        exact hh a b ha hb
    rw [he, smooth_iff_nonunit_x h]
    change _ ↔ Point.some x y h = 0 ∨ ‖(Point.some x y h).xRep 0‖ ≠ 1
    simp only [Point.some_ne_zero, Point.xRep_some, Matrix.cons_val_zero, false_or]

theorem explicit_smooth_reduction_index_two :
    (AddSubgroup.closure (smoothAtMinimal ℤ_[2] ℚ_[2] W)).index = 2 := by
  rw [explicit_smoothSet_eq, explicit_closure_index_eq_two]

open IsDedekindDomain HeightOneSpectrum
open ATK.BSDE32OddReduction ATK.BSDRefinada
local instance : DecidableEq (placeTwo.adicCompletion ℚ) := Classical.decEq _

set_option maxHeartbeats 1200000 in
/-- The exact remaining transport: an additive equivalence identifying the smooth
reduction sets computes the Tamagawa number in the repository's chosen completion.
The arithmetic value itself is not a premise. -/
theorem tamagawa_E32_of_smooth_addEquiv
    (e : W.toAffine.Point ≃+
      ((ATK.L4Base.E32.baseChange (placeTwo.adicCompletion ℚ)).minimal
        (placeTwo.adicCompletionIntegers ℚ)).toAffine.Point)
    (h : e '' smoothAtMinimal ℤ_[2] ℚ_[2] W =
      smoothAtMinimal (placeTwo.adicCompletionIntegers ℚ) (placeTwo.adicCompletion ℚ)
        ((ATK.L4Base.E32.baseChange (placeTwo.adicCompletion ℚ)).minimal
          (placeTwo.adicCompletionIntegers ℚ))) :
    tamagawa ATK.L4Base.E32 = 2 := by
  rw [tamagawa_E32_eq_factor_two]
  unfold fatorTamagawa tamagawaLocal
  rw [← chosen_smoothAtMinimal_eq, ← h]
  let S := smoothAtMinimal ℤ_[2] ℚ_[2] W
  have hm : (AddSubgroup.closure S).map e.toAddMonoidHom = AddSubgroup.closure (e '' S) := by
    apply le_antisymm
    · rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
      intro a ha
      exact AddSubgroup.subset_closure ⟨a,ha,rfl⟩
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨a,AddSubgroup.subset_closure ha,rfl⟩
  rw [← hm]
  exact (AddSubgroup.index_map_of_bijective (f := e.toAddMonoidHom) e.bijective (AddSubgroup.closure S)).trans explicit_smooth_reduction_index_two

end
end ATK.BSDE32SmoothSet

#print axioms ATK.BSDE32SmoothSet.chosen_smoothAtMinimal_eq
#print axioms ATK.BSDE32SmoothSet.explicit_smoothSet_eq
#print axioms ATK.BSDE32SmoothSet.explicit_smooth_reduction_index_two

#print axioms ATK.BSDE32SmoothSet.tamagawa_E32_of_smooth_addEquiv
