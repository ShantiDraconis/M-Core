import ATK.LEGI.Correspondence
-- Serve a: fidelidade de modelo (Hodge B5, YM B7) pela fibra, e RH pela contração do defeito (rota D_N); sem baixa.
namespace ATK.LEGI
theorem fiber_reconstruction {X Y : Type*} (f : X → Y) (P : X → Prop) :
    (∃ Q : Y → Prop, ∀ x, P x ↔ Q (f x)) ↔
    (∀ x y, f x = f y → (P x ↔ P y)) := by
  constructor
  · rintro ⟨Q,hQ⟩ x y h
    rw [hQ x, hQ y, h]
  · intro h
    refine ⟨fun y => ∃ x, f x = y ∧ P x, ?_⟩
    intro x
    constructor
    · intro hx
      exact ⟨x,rfl,hx⟩
    · rintro ⟨y,hy,hp⟩
      exact (h y x hy).mp hp

theorem residual_contraction {X : Type*} (T : X → X) (D : X → ℝ)
    (q : ℝ) (hq : 0 ≤ q) (h : ∀ x, D (T x) ≤ q * D x) :
    ∀ (n : ℕ) (x : X), D ((T^[n]) x) ≤ q^n * D x := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply']
    calc
      D (T ((T^[n]) x)) ≤ q * D ((T^[n]) x) := h _
      _ ≤ q * (q^n * D x) := mul_le_mul_of_nonneg_left (ih x) hq
      _ = q^(n+1) * D x := by rw [pow_succ]; ring
end ATK.LEGI
