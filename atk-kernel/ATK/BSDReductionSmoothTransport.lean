import ATK.BSDMinimalModelTransport
import Mathlib.NumberTheory.Padics.RingHoms

namespace ATK.BSDReductionSmoothTransport

open WeierstrassCurve

private theorem nonsingular_origin_scale {F : Type*} [Field F]
    (W : WeierstrassCurve F) (u : Fˣ) (s : F) :
    ((VariableChange.mk u 0 s 0) • W).toAffine.Nonsingular 0 0 ↔
      W.toAffine.Nonsingular 0 0 := by
  by_cases ha : W.a₃ = 0
  · simp [Affine.nonsingular_zero, variableChange_def, ha, mul_eq_zero, Units.ne_zero]
  · simp [Affine.nonsingular_zero, variableChange_def, ha, mul_eq_zero, Units.ne_zero]

/-- Admissible coordinates carry a smooth affine point to a smooth affine point, in either
direction. This applies to residue fields of characteristic two. -/
theorem nonsingular_change_iff {F : Type*} [Field F]
    (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    (C • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular ((C.u : F)^2*x+C.r)
        ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t) := by
  let X := (C.u : F)^2*x+C.r
  let Y := (C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t
  calc
    _ ↔ ((VariableChange.mk 1 x 0 y * C) • W).toAffine.Nonsingular 0 0 := by
      rw [mul_smul]
      exact Affine.nonsingular_iff_variableChange x y
    _ ↔ (((VariableChange.mk C.u 0 C.s 0) *
          (VariableChange.mk 1 X 0 Y)) • W).toAffine.Nonsingular 0 0 := by
      have hm : VariableChange.mk 1 x 0 y * C =
      VariableChange.mk C.u 0 C.s 0 *
        VariableChange.mk 1 ((C.u : F)^2*x+C.r)
          0 ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t) := by
        ext <;> simp [VariableChange.mul_def] <;> ring
      rw [hm]
    _ ↔ _ := by
      rw [mul_smul, nonsingular_origin_scale]
      exact (Affine.nonsingular_iff_variableChange X Y).symm

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The explicit E32 special fiber over F₂ has just one singular affine point. -/
theorem E32_specialFiber_singular {x y : ZMod 2}
    (he : (⟨0,0,0,-1,0⟩ : WeierstrassCurve (ZMod 2)).toAffine.Equation x y) :
    ¬ (⟨0,0,0,-1,0⟩ : WeierstrassCurve (ZMod 2)).toAffine.Nonsingular x y ↔
      x = 1 ∧ y = 0 := by
  rw [Affine.nonsingular_iff', and_iff_right he]
  rw [Affine.equation_iff] at he
  have h : ∀ x y : ZMod 2, y^2 = x^3 + (-1)*x →
      ((¬ (0*y - (3*x^2 + 2*0*x + (-1)) ≠ 0 ∨ 2*y + 0*x*y + 0 ≠ 0)) ↔
        x = 1 ∧ y = 0) := by decide
  simpa using h x y (by simpa using he)

open IsLocalRing IsDiscreteValuationRing

theorem nonsingular_residue_change_iff
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W W' : WeierstrassCurve K) [IsMinimal R W] [IsMinimal R W']
    (C : VariableChange K) (hC : C • W = W') (hne : W.Δ ≠ 0) :
    ∃ D : VariableChange R, D.baseChange K = C ∧
      ∀ x y : R, (W'.reduction R).toAffine.Nonsingular (residue R x) (residue R y) ↔
        (W.reduction R).toAffine.Nonsingular
          (residue R ((D.u : R)^2*x+D.r))
          (residue R ((D.u : R)^3*y+(D.u : R)^2*D.s*x+D.t)) := by
  obtain ⟨D,hD,hr⟩ := ATK.BSDMinimalModelTransport.residue_change_between_minimal R K C hC hne
  refine ⟨D,hD,fun x y => ?_⟩
  rw [← hr]
  simpa [map_add, map_mul, map_pow, VariableChange.map] using
    nonsingular_change_iff (W.reduction R) (D.map (residue R)) (residue R x) (residue R y)

end ATK.BSDReductionSmoothTransport

#print axioms ATK.BSDReductionSmoothTransport.nonsingular_change_iff
#print axioms ATK.BSDReductionSmoothTransport.nonsingular_residue_change_iff

#print axioms ATK.BSDReductionSmoothTransport.E32_specialFiber_singular
