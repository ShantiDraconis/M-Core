import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
open Real

namespace CriticalBarrierClayTarget

abbrev Vec3 := Fin 3 → ℝ

/-- Frozen target constants used by the current audit convention. -/
def C_Bernstein : ℝ := 4.0
def C_CZ : ℝ := 1.5
def C_Sobolev_R3 : ℝ := 0.62
def C_error : ℝ := C_Bernstein * C_Sobolev_R3
def deltaAlignment : ℝ := 0.1
def kappa (ν Λ : ℝ) : ℝ := ν * Λ^2 / 4.0
def cstar (ν : ℝ) : ℝ := ν / C_error

/-- Minimal abstract state used only to type the TARGET dependency chain. -/
structure FluidState where
  ν : ℝ
  Λ : ℝ
  R : ℝ
  E0 : ℝ

/-- Abstract normalized alignment variable. A concrete PDE file must replace this
    by the actual high-frequency/low-strain pairing. -/
def AlignmentRatio (numerator strainNorm highEnergy : ℝ) : ℝ :=
  if strainNorm * highEnergy = 0 then 0
  else numerator / (strainNorm * highEnergy)

/-- Refined repository hypothesis target. This is intentionally abstract here. -/
structure HRepoRefinedTarget where
  lowL3 : ℝ
  highEnstrophy : ℝ
  lowL3_nonneg : 0 ≤ lowL3
  highEnstrophy_nonneg : 0 ≤ highEnstrophy


-- The original declared axioms are recorded as propositions, not asserted.
def AlignmentStatement : Prop :=
  ∀ (st : FluidState), 0 < st.ν → 10 ≤ st.Λ → HRepoRefinedTarget →
    ∀ alignment : ℝ, alignment ≤ 1-deltaAlignment

def FluxStatement : Prop :=
  ∀ (st : FluidState) (Pi : ℝ), 0 < st.ν → 10 ≤ st.Λ →
    Pi ≤ kappa st.ν st.Λ * st.R + C_error * st.Λ^(-0.5 : ℝ) * st.R

theorem no_unrestricted_alignment : ¬ AlignmentStatement := by
  intro h
  have hh := h ⟨1,10,0,0⟩ (by norm_num) (by norm_num)
    ⟨0,0,le_rfl,le_rfl⟩ 1
  norm_num [deltaAlignment] at hh

theorem no_unrestricted_flux : ¬ FluxStatement := by
  intro h
  have hh := h ⟨1,10,0,0⟩ 1 (by norm_num) (by norm_num)
  norm_num at hh

-- Algebraic repair: normalized alignment and a separate nonnegative product.
theorem alignment_reconstruct {n s e : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e)
    (hzero : s*e=0 → n=0) (ha : AlignmentRatio n s e ≤ 1-deltaAlignment) :
    n ≤ (1-deltaAlignment)*s*e := by
  by_cases hz : s*e=0
  · rw [hzero hz, mul_assoc, hz, mul_zero]
  · have hp : 0 < s*e := lt_of_le_of_ne (mul_nonneg hs he) (Ne.symm hz)
    unfold AlignmentRatio at ha
    rw [if_neg hz] at ha
    rw [mul_assoc]
    exact (div_le_iff₀ hp).mp ha

theorem C_error_eq : C_error = 2.48 := by norm_num [C_error,C_Bernstein,C_Sobolev_R3]
theorem homogeneous_decay_rate_test : (1:ℝ)*10^2-kappa 1 10=75 := by norm_num [kappa]
theorem cstar_test : cstar 1 = 1/2.48 := by norm_num [cstar,C_error,C_Bernstein,C_Sobolev_R3]

-- Actual algebraic sufficient condition for positive damping.
theorem absorption_margin (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hbudget : C_error * Λ^(-0.5 : ℝ) ≤ ν * Λ^2 / 4) :
    ν*Λ^2 - (kappa ν Λ + C_error * Λ^(-0.5 : ℝ)) ≥ ν*Λ^2 / 2 := by
  unfold kappa
  linarith
#print axioms no_unrestricted_alignment
#print axioms no_unrestricted_flux
#print axioms alignment_reconstruct
#print axioms C_error_eq
#print axioms homogeneous_decay_rate_test
#print axioms cstar_test
#print axioms absorption_margin
end CriticalBarrierClayTarget
