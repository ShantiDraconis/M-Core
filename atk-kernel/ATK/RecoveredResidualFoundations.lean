-- Recovered verbatim from external/pi/formal/ResidualFoundations.lean blob 149996bfd882943a8b87cff5699010f1c3de9017
import Mathlib
namespace ResidualFoundations

noncomputable def trunc (x : ℝ) (n : ℕ) : ℝ :=
  (⌊(10:ℝ)^n*x⌋ : ℝ) / (10:ℝ)^n
noncomputable def remnant (x : ℝ) (n : ℕ) : ℝ := x - trunc x n
noncomputable def tail (x : ℝ) (n : ℕ) : ℝ :=
  (10:ℝ)^n*x - (⌊(10:ℝ)^n*x⌋ : ℝ)

theorem reconstruct (x : ℝ) (n : ℕ) :
    trunc x n + remnant x n = x := by
  unfold remnant
  ring

theorem transport (x : ℝ) (n : ℕ) :
    (10:ℝ)^n * remnant x n = tail x n := by
  unfold remnant trunc tail
  have h : (10:ℝ)^n ≠ 0 := by positivity
  rw [mul_sub, mul_div_cancel₀ _ h]
  <;> ring

theorem scale_recovery (c eta : ℝ) (h : eta ≠ 0) :
    (c*eta)/eta = c := by
  field_simp

theorem scale_separation (c d eta : ℝ) (h : eta ≠ 0) :
    c*eta = d*eta ↔ c = d := by
  constructor
  · intro he
    exact mul_right_cancel₀ h he
  · intro he
    rw [he]

theorem scale_add (c d eta : ℝ) :
    (c+d)*eta = c*eta+d*eta := by ring

theorem scale_mul (c d eta : ℝ) :
    (c*d)*eta = c*(d*eta) := by ring

theorem kernel_intersection {V W U : Type*}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    (A : V →+ W) (B : V →+ U)
    (h : ∀ v, A v = 0 → B v = 0 → v = 0) :
    Function.Injective (fun v => (A v, B v)) := by
  intro x y he
  have ha : A x = A y := congrArg Prod.fst he
  have hb : B x = B y := congrArg Prod.snd he
  apply sub_eq_zero.mp
  apply h
  · rw [map_sub, ha, sub_self]
  · rw [map_sub, hb, sub_self]

end ResidualFoundations
#print axioms ResidualFoundations.reconstruct
#print axioms ResidualFoundations.transport
#print axioms ResidualFoundations.scale_recovery
#print axioms ResidualFoundations.scale_separation
#print axioms ResidualFoundations.scale_add
#print axioms ResidualFoundations.scale_mul
#print axioms ResidualFoundations.kernel_intersection
