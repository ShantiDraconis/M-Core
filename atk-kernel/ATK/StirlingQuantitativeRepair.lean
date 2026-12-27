import Mathlib.Analysis.SpecialFunctions.Stirling

open Filter Topology
open scoped Real Asymptotics
namespace ATK.StirlingQuantitativeRepair

/-- Genuine log remainder, indexed at positive integers. Replaces the
ill-typed expansion "at top : ℝ" in the historical Taylor module. -/
noncomputable def remainder (n : ℕ) : ℝ :=
  Real.log (Stirling.stirlingSeq (n+1)) - Real.log (Real.sqrt Real.pi)

theorem remainder_limit : Tendsto remainder atTop (𝓝 0) := by
  have hlog : ContinuousAt Real.log (Real.sqrt Real.pi) :=
    Real.continuousAt_log (by positivity)
  have ht := hlog.tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have hs := ht.comp (tendsto_add_atTop_nat 1)
  unfold remainder
  simpa [Function.comp_def] using hs.sub
    (tendsto_const_nhds (x := Real.log (Real.sqrt Real.pi)))

theorem remainder_nonneg (n : ℕ) : 0 ≤ remainder n := by
  unfold remainder
  exact sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Stirling.sqrt_pi_le_stirlingSeq (Nat.succ_ne_zero n)))

theorem remainder_step (n : ℕ) :
    remainder n - remainder (n+1) ≤
      1 / (12 * ((n : ℝ)+1)) - 1 / (12 * ((n : ℝ)+2)) := by
  have h := Stirling.log_stirlingSeq_sdiff_le (n+1)
  have he : (1:ℝ) / (12 * ((n:ℝ)+1) * ((n:ℝ)+2)) =
      1 / (12 * ((n:ℝ)+1)) - 1 / (12 * ((n:ℝ)+2)) := by
    have h1 : (n:ℝ)+1 ≠ 0 := by positivity
    have h2 : (n:ℝ)+2 ≠ 0 := by positivity
    field_simp
    <;> ring
  rw [← he]
  push_cast at h
  rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring] at h
  unfold remainder
  linarith [h]

theorem remainder_upper (n : ℕ) :
    remainder n ≤ 1 / (12 * ((n:ℝ)+1)) := by
  let g : ℕ → ℝ := fun n => remainder n - 1 / (12 * ((n:ℝ)+1))
  have hm : Monotone g := monotone_nat_of_le_succ (by
    intro i
    dsimp [g]
    push_cast
    rw [show (i:ℝ)+1+1 = (i:ℝ)+2 by ring]
    linarith [remainder_step i])
  have hInv : Tendsto (fun i : ℕ => 1 / (12 * ((i:ℝ)+1))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/12 : ℝ)
    convert h using 1
    · ext i
      have hi : (i:ℝ)+1 ≠ 0 := by positivity
      field_simp
      <;> ring
    · ring
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa [g] using remainder_limit.sub hInv
  have h := hm.ge_of_tendsto hg n
  exact sub_nonpos.mp h

/-- Explicit quantitative Robbins-type upper and lower log certificate. -/
theorem log_factorial_bounds (n : ℕ) :
    let m : ℝ := (n:ℝ)+1
    let a := m * Real.log m - m + Real.log m / 2 + Real.log (2*Real.pi) / 2
    a ≤ Real.log (Nat.factorial (n+1)) ∧
    Real.log (Nat.factorial (n+1)) ≤ a + 1/(12*m) := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hp : Real.pi ≠ 0 := by positivity
  have he := Stirling.log_stirlingSeq_formula (n+1)
  push_cast at he
  rw [Real.log_div hn (by positivity), Real.log_exp,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hn] at he
  have hpi : Real.log (Real.sqrt Real.pi) = Real.log Real.pi / 2 :=
    Real.log_sqrt (by positivity)
  have h2pi : Real.log (2*Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) hp
  have hlow := remainder_nonneg n
  have hup := remainder_upper n
  unfold remainder at hlow hup
  rw [hpi, he] at hlow hup
  dsimp
  rw [h2pi]
  constructor <;> nlinarith

end ATK.StirlingQuantitativeRepair
#print axioms ATK.StirlingQuantitativeRepair.remainder_limit
#print axioms ATK.StirlingQuantitativeRepair.remainder_nonneg
#print axioms ATK.StirlingQuantitativeRepair.remainder_step
#print axioms ATK.StirlingQuantitativeRepair.remainder_upper
#print axioms ATK.StirlingQuantitativeRepair.log_factorial_bounds
