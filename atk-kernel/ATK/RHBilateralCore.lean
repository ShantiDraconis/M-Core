import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
namespace ATK.RHBilateralCore
-- Named arithmetic dependency, not assumed theorems of RH.
variable {W : Type} (D : ℕ → ℝ) (R : (N : ℕ) → (Fin N → ℝ) → ℝ)
def Approximation : Prop := ∀ ε : ℝ, 0 < ε → ∃ N, D N < ε
def PositiveFloor : Prop := ∃ μ : ℝ, 0 < μ ∧ ∀ N, μ ≤ D N
def CoefficientApproximation : Prop := ∀ ε : ℝ, 0 < ε →
    ∃ N, ∃ c : Fin N → ℝ, R N c < ε

theorem approximation_iff_no_floor : Approximation D ↔ ¬ PositiveFloor D := by
  unfold Approximation PositiveFloor
  push_neg
  rfl

theorem approximation_of_coefficients
    (hcompare : ∀ N c, D N ≤ R N c) (h : CoefficientApproximation R) :
    Approximation D := by
  intro ε hp
  obtain ⟨N,c,hc⟩ := h ε hp
  exact ⟨N,lt_of_le_of_lt (hcompare N c) hc⟩

theorem no_witness_of_approximation
    (condensacao : W → PositiveFloor D) (h : Approximation D) : IsEmpty W :=
  ⟨fun ρ => (approximation_iff_no_floor D).mp h (condensacao ρ)⟩

-- A single coefficient tuple below its witness-specific floor suffices.
theorem no_witness_of_local_escape
    (μ : W → ℝ)
    (floor : ∀ ρ : W, ∀ N c, μ ρ ≤ R N c)
    (escape : ∀ ρ : W, ∃ N, ∃ c : Fin N → ℝ, R N c < μ ρ) : IsEmpty W := by
  refine ⟨fun ρ => ?_⟩
  obtain ⟨N,c,hc⟩ := escape ρ
  exact (not_lt_of_ge (floor ρ N c)) hc

theorem local_escape_iff_empty
    (μ : W → ℝ)
    (floor : ∀ ρ : W, ∀ N c, μ ρ ≤ R N c) :
    (∀ ρ : W, ∃ N, ∃ c : Fin N → ℝ, R N c < μ ρ) ↔ IsEmpty W := by
  constructor
  · exact no_witness_of_local_escape R μ floor
  · intro h ρ
    exact (h.false ρ).elim

theorem rh_of_approximation (RH : Prop) (equiv : RH ↔ IsEmpty W)
    (condensacao : W → PositiveFloor D) (h : Approximation D) : RH :=
  equiv.mpr (no_witness_of_approximation D condensacao h)

theorem rh_of_coefficients (RH : Prop) (equiv : RH ↔ IsEmpty W)
    (condensacao : W → PositiveFloor D) (hcompare : ∀ N c, D N ≤ R N c)
    (h : CoefficientApproximation R) : RH :=
  rh_of_approximation D RH equiv condensacao (approximation_of_coefficients D R hcompare h)

-- Cumulative relative loss. For zero denominators totalized real division is
-- explicit; the floor argument only uses denominators that are strictly positive.
noncomputable def loss (n : ℕ) : ℝ := 1 - D (n+1) / D n
noncomputable def accumulated : ℕ → ℝ
  | 0 => 0
  | n+1 => accumulated n + loss D n
theorem floor_bounds_step (μ : ℝ) (hp : 0 < μ) (hf : ∀ n, μ ≤ D n)
    (hm : Antitone D) (n : ℕ) :
    μ * loss D n ≤ D n - D (n+1) := by
  have hd : 0 < D n := lt_of_lt_of_le hp (hf n)
  have hdn : D (n+1) ≤ D n := hm (Nat.le_succ n)
  unfold loss
  have hq : 0 ≤ 1 - D (n+1)/D n := sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by simpa using hdn))
  calc
    μ * (1 - D (n+1)/D n) ≤ D n * (1 - D (n+1)/D n) :=
      mul_le_mul_of_nonneg_right (hf n) hq
    _ = D n - D (n+1) := by field_simp <;> ring

theorem floor_bounds_accumulated (μ : ℝ) (hp : 0 < μ) (hf : ∀ n, μ ≤ D n)
    (hm : Antitone D) (n : ℕ) :
    μ * accumulated D n ≤ D 0 - D n := by
  induction n with
  | zero => simp [accumulated]
  | succ n ih =>
    rw [accumulated, mul_add]
    linarith [floor_bounds_step D μ hp hf hm n]

theorem unbounded_loss_implies_approximation (hmono : Antitone D)
    (hunbounded : ∀ B : ℝ, ∃ N, B < accumulated D N) : Approximation D := by
  apply (approximation_iff_no_floor D).mpr
  rintro ⟨μ,hp,hf⟩
  obtain ⟨N,hN⟩ := hunbounded (D 0 / μ)
  have hlt : D 0 < accumulated D N * μ := (div_lt_iff₀ hp).mp hN
  have hbound := floor_bounds_accumulated D μ hp hf hmono N
  nlinarith [hf N]

-- Finite monotone observations can always be extended by a positive floor.
theorem finite_prefix_does_not_force_approximation (N : ℕ)
    (hmono : Antitone D) (hp : 0 < D N) :
    ∃ E : ℕ → ℝ, Antitone E ∧ (∀ n ≤ N, E n = D n) ∧ PositiveFloor E := by
  refine ⟨fun n => D (min n N), ?_, ?_, ?_⟩
  · intro n m h
    exact hmono (min_le_min_right N h)
  · intro n hn
    change D (min n N) = D n
    rw [min_eq_left hn]
  · exact ⟨D N, hp, fun n => hmono (min_le_right n N)⟩

#print axioms approximation_iff_no_floor
#print axioms approximation_of_coefficients
#print axioms no_witness_of_approximation
#print axioms no_witness_of_local_escape
#print axioms local_escape_iff_empty
#print axioms rh_of_approximation
#print axioms rh_of_coefficients
#print axioms floor_bounds_step
#print axioms floor_bounds_accumulated
#print axioms unbounded_loss_implies_approximation
#print axioms finite_prefix_does_not_force_approximation
end ATK.RHBilateralCore
