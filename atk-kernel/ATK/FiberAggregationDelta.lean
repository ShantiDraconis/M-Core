import Mathlib
namespace ATK.FiberAggregationDelta

theorem compatible_of_reconstruction {X Y Z : Type*}
    (f : X → Y) (r : Y → X) (g : X → Z)
    (hr : ∀ x, r (f x) = x) :
    ∀ x y, f x = f y → g x = g y := by
  intro x y h
  rw [← hr x, ← hr y, h]

theorem bridge_of_reconstruction {X Y Z : Type*}
    (f : X → Y) (r : Y → X) (g : X → Z)
    (hr : ∀ x, r (f x) = x) :
    ∃ T : Y → Z, ∀ x, T (f x) = g x :=
  ⟨g ∘ r, fun x => by rw [Function.comp_apply, hr]⟩

theorem mixed_multiplier_bound (a b s : ℝ)
    (h : a^2 + b^2 ≤ s) : 2 * |a*b| ≤ s := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem tracefree_energy (d p : ℝ) (hd : d ≠ 0) (hp : p = 1) :
    p - 2*p/d + d*(1/d)^2 = (d-1)/d := by
  subst p
  field_simp
  <;> ring

end ATK.FiberAggregationDelta
#print axioms ATK.FiberAggregationDelta.compatible_of_reconstruction
#print axioms ATK.FiberAggregationDelta.bridge_of_reconstruction
#print axioms ATK.FiberAggregationDelta.mixed_multiplier_bound
#print axioms ATK.FiberAggregationDelta.tracefree_energy
