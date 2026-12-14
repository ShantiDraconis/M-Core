import Mathlib
namespace SD001SemanticComposition
theorem zero_reflect_chain {A B C : Type*} (f : A → B) (g : B → C)
    (P : A → Prop) (Q : B → Prop) (R : C → Prop)
    (hf : ∀ x, P x ↔ Q (f x)) (hg : ∀ y, Q y ↔ R (g y))
    (x : A) (h : R (g (f x))) : P x :=
  (hf x).mpr ((hg (f x)).mpr h)
theorem quotient_observable {A B : Type*} (f : A → B)
    (h : ∀ x y, f x = f y) (x y : A) : f x = f y := h x y
theorem simultaneous {A : Type*} (P Q R : A → Prop)
    (h : ∀ x, P x ↔ Q x ∧ R x) (x : A) (hq : Q x) (hr : R x) : P x :=
  (h x).mpr ⟨hq, hr⟩
theorem exact_residual (r : ℝ) : r^2 / (1+r^2) = 0 ↔ r = 0 := by
  have hd : 1+r^2 ≠ 0 := by positivity
  simp [div_eq_zero_iff, hd]
end SD001SemanticComposition
#print axioms SD001SemanticComposition.zero_reflect_chain
#print axioms SD001SemanticComposition.quotient_observable
#print axioms SD001SemanticComposition.simultaneous
#print axioms SD001SemanticComposition.exact_residual
