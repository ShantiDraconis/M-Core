import Mathlib
namespace SD001TransportClaims
theorem compose_obstruction {A B C : Type*} (f : A → B) (g : B → C)
    (P : A → Prop) (Q : B → Prop) (R : C → Prop)
    (hf : ∀ a, P a ↔ Q (f a)) (hg : ∀ b, Q b ↔ R (g b)) :
    ∀ a, P a ↔ R (g (f a)) := fun a => (hf a).trans (hg (f a))
theorem exclusion {A B : Type*} (f : A → B) (P : A → Prop) (Q : B → Prop)
    (h : ∀ a, P a → Q (f a)) (z : ∀ b, ¬ Q b) : ∀ a, ¬ P a :=
  fun a ha => z (f a) (h a ha)
theorem normalized_injective (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : r^2/(1+r^2) = s^2/(1+s^2)) : r = s := by
  have h1 : 1+r^2 ≠ 0 := by positivity
  have h2 : 1+s^2 ≠ 0 := by positivity
  have hh := (div_eq_div_iff h1 h2).mp h
  have he : r^2 = s^2 := by nlinarith
  nlinarith
theorem product_bound (a : ℝ) : a*(1-a) ≤ 1/4 := by
  nlinarith [sq_nonneg (a-1/2)]
theorem projection_counterexample : ∃ x : ℝ × ℝ, x ≠ 0 ∧ x.1 = 0 := by
  refine ⟨(0,1), ?_, rfl⟩
  intro h
  have hh := congrArg Prod.snd h
  norm_num at hh
end SD001TransportClaims
#print axioms SD001TransportClaims.compose_obstruction
#print axioms SD001TransportClaims.exclusion
#print axioms SD001TransportClaims.normalized_injective
#print axioms SD001TransportClaims.product_bound
#print axioms SD001TransportClaims.projection_counterexample
