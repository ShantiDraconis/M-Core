import Mathlib
import PiExactLinkage
import PiInteractionClosure
import PiEnergyDyad
import PiHaarReconvergence
import TailFiniteInfinite

namespace PiAsymptoticClosure
noncomputable def sign (n : Nat) : Int :=
  if PiExactLinkage.decimalPrefix Real.pi (n+1) % 2 = 0 then 1 else -1
def residual (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => residual a n + a n
def interaction (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => interaction a n + residual a n * a n
theorem sign_unit (n : Nat) : sign n ^ 2 = 1 := by
  unfold sign
  split <;> norm_num
theorem energy_identity (a : Nat → Int) (h : ∀ n, a n ^ 2 = 1) (n : Nat) :
    residual a n ^ 2 = (n : Int) + 2 * interaction a n := by
  induction n with
  | zero => simp [residual, interaction]
  | succ n ih =>
    simp only [residual, interaction, Nat.cast_succ]
    nlinarith [h n]
theorem pi_energy (n : Nat) :
    residual sign n ^ 2 = (n : Int) + 2 * interaction sign n :=
  energy_identity sign sign_unit n
theorem envelope_iff (B : Nat → Int) :
    (∀ n, residual sign n ^ 2 ≤ B n) ↔
    (∀ n, 2 * interaction sign n ≤ B n - (n : Int)) := by
  constructor <;> intro h n
  · have hh := h n
    rw [pi_energy] at hh
    omega
  · rw [pi_energy]
    have hh := h n
    omega
theorem exact_slack_step (a : Nat → Int) (B : Nat → Int)
    (h : ∀ n, a n ^ 2 = 1) (n : Nat) :
    B (n+1) - residual a (n+1)^2 =
    B n - residual a n^2 + (B (n+1)-B n) -
      (2*residual a n*a n+1) := by
  simp only [residual]
  nlinarith [h n]
def GlobalBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : Nat, 0 < n → |(residual sign n : ℝ)| ≤ C * (n : ℝ) ^ (1/2 + ε)
def InteractionBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : Nat, 0 < n →
      2 * (interaction sign n : ℝ) ≤
        (C * (n : ℝ) ^ (1/2 + ε))^2 - (n : ℝ)
theorem global_iff_interaction : GlobalBound ↔ InteractionBound := by
  unfold GlobalBound InteractionBound
  constructor <;> intro h ε he
  · obtain ⟨C,hC,hb⟩ := h ε he
    refine ⟨C,hC,?_⟩
    intro n hn
    have hi : (residual sign n : ℝ)^2 = (n : ℝ)+2*(interaction sign n : ℝ) := by exact_mod_cast pi_energy n
    have hh := hb n hn
    have hp : 0 ≤ C * (n : ℝ) ^ (1/2+ε) := by positivity
    nlinarith [sq_abs (residual sign n : ℝ)]
  · obtain ⟨C,hC,hb⟩ := h ε he
    refine ⟨C,hC,?_⟩
    intro n hn
    have hi : (residual sign n : ℝ)^2 = (n : ℝ)+2*(interaction sign n : ℝ) := by exact_mod_cast pi_energy n
    have hh := hb n hn
    have hp : 0 ≤ C * (n : ℝ) ^ (1/2+ε) := by positivity
    have ha := abs_nonneg (residual sign n : ℝ)
    nlinarith [sq_abs (residual sign n : ℝ)]
#print axioms sign_unit
#print axioms energy_identity
#print axioms pi_energy
#print axioms envelope_iff
#print axioms exact_slack_step
#print axioms global_iff_interaction
end PiAsymptoticClosure
