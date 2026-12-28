import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import ATK.PerelmanNSScalarYoung

/-! Repaired historical consumer slice. Grouped structure fields of
StabilizedHypothetical.lean are explicitly split for Lean 4.35.
The theorem statements and logic are retained. No PDE premise is asserted. -/
noncomputable section
namespace ATK.PerelmanNSFieldReplay

def ν : ℝ := 1 / 100
def E0 : ℝ := 1
def δTail : ℝ := 1 / 20
def Φ : ℝ := 3 / 5
def CBS : ℝ := 2
def θ : ℝ := Φ / (1 + Φ)

theorem theta_exact : θ = 3 / 8 := by norm_num [θ, Φ]
theorem theta_strict : 0 ≤ θ ∧ θ < 1 := by rw [theta_exact]; norm_num
theorem time_coefficient_budget : CBS * Φ ^ 2 * (E0 / (2 * ν)) = 36 := by
  norm_num [CBS, Φ, E0, ν]

structure PrincipalValueTailCertificate where
  numerator : ℝ → ℝ
  denominator : ℝ → ℝ
  eta : ℝ → ℝ
  hNumerator : ∀ t, 0 ≤ numerator t
  hDenominator : ∀ t, 0 ≤ denominator t
  ratioOnNonzero : ∀ t, denominator t ≠ 0 → eta t = numerator t / denominator t
  zeroBranch : ∀ t, denominator t = 0 → numerator t = 0
  tailBound : ∀ t, eta t ≤ δTail

structure LerayEnergyCertificate where
  totalGradU2 : ℝ
  hTotalGradU2 : 0 ≤ totalGradU2
  energy : totalGradU2 ≤ E0 / (2 * ν)

theorem G1d2_time_integral_bound
    (hEnergy : LerayEnergyCertificate) (totalA : ℝ)
    (hA : totalA ≤ CBS * Φ ^ 2 * hEnergy.totalGradU2) : totalA ≤ 36 := by
  calc
    totalA ≤ CBS * Φ ^ 2 * hEnergy.totalGradU2 := hA
    _ ≤ CBS * Φ ^ 2 * (E0 / (2 * ν)) := by
      exact mul_le_mul_of_nonneg_left hEnergy.energy (by norm_num [CBS, Φ])
    _ = 36 := time_coefficient_budget

structure EnstrophyState where
  y : ℝ → ℝ
  yDerivative : ℝ → ℝ
  z : ℝ → ℝ
  stretch : ℝ → ℝ
  a : ℝ → ℝ
  hy : ∀ t, 0 ≤ y t
  hz : ∀ t, 0 ≤ z t
  ha : ∀ t, 0 ≤ a t

structure SignedDepletion (d : EnstrophyState) where
  θValue : ℝ
  hθ0 : 0 ≤ θValue
  hθ1 : θValue < 1
  balance : ∀ t, d.yDerivative t / 2 + ν * d.z t = d.stretch t
  stretching : ∀ t, d.stretch t ≤ θValue * ν * d.z t + d.a t * d.y t

theorem G2_differential (d : EnstrophyState) (h : SignedDepletion d) :
    ∀ t, d.yDerivative t + 2 * (1 - h.θValue) * ν * d.z t ≤
      2 * d.a t * d.y t := by
  intro t
  have hb := h.balance t
  have hs := h.stretching t
  linarith

/-- Exact weighted-tail criterion; unlike an unweighted percentile, it
controls the ratio of the actual weighted numerator to total mass. -/
theorem tail_iff_weight_dominance (n m : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hp : 0 < n+m) : n/(n+m) ≤ δTail ↔ 19*n ≤ m := by
  unfold δTail
  rw [div_le_iff₀ hp]
  constructor <;> intro h <;> linarith

/-- Fill every tail certificate field from one weighted-mass inequality.
The claimed weights themselves still have to come from the PDE. -/
def tail_of_weight_dominance (n m : ℝ → ℝ) (hn : ∀ t, 0 ≤ n t)
    (hm : ∀ t, 0 ≤ m t) (hdom : ∀ t, 19*n t ≤ m t) :
    PrincipalValueTailCertificate where
  numerator := n
  denominator := fun t => n t + m t
  eta := fun t => n t / (n t + m t)
  hNumerator := hn
  hDenominator := fun t => add_nonneg (hn t) (hm t)
  ratioOnNonzero := by intros; rfl
  zeroBranch := by intro t h; linarith [hn t, hm t]
  tailBound := by
    intro t
    by_cases h : n t + m t = 0
    · simp [h, δTail]
    · exact (tail_iff_weight_dominance _ _ (hn t) (hm t)
        (lt_of_le_of_ne (add_nonneg (hn t) (hm t)) (Ne.symm h))).mpr (hdom t)

/-- The weaker y^(1/2) gain already suffices for an energy-controlled
coefficient, since u=t² when y=t⁴. Exact historical constant requirement. -/
theorem historical_gain (C t v : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (hsmall : C^4 ≤ 9/25000000) :
    C*t^2*v^3 ≤ θ*ν*v^4 + (CBS*Φ^2)*(t^4)^2 := by
  have h := ATK.PerelmanNSScalarYoung.sharp_young C (t^2) v (3/800)
    hC (sq_nonneg _) hv (by norm_num)
  have hK : 27*C^4/(256*(3/800 : ℝ)^3) ≤ CBS*Φ^2 := by
    norm_num [CBS, Φ] at *
    linarith
  have hh := mul_le_mul_of_nonneg_right hK (sq_nonneg (t^4))
  rw [theta_exact]
  unfold ν
  calc
    C*t^2*v^3 ≤ (3/800)*v^4 + 27*C^4*(t^2)^4/(256*(3/800 : ℝ)^3) := h
    _ = (3/8)*(1/100)*v^4 + (27*C^4/(256*(3/800 : ℝ)^3))*(t^4)^2 := by ring
    _ ≤ (3/8)*(1/100)*v^4 + (CBS*Φ^2)*(t^4)^2 := by linarith only [hh]

/-- Use the historical consumer with exact state data, not a dummy state.
The sole gain inequality and energy-coefficient identification remain inputs. -/
def depletion_of_energy_gain (d : EnstrophyState) (C : ℝ) (hC : 0 ≤ C)
    (hsmall : C^4 ≤ 9/25000000)
    (Y Z : ℝ → ℝ) (hY : ∀ t, 0 ≤ Y t) (hZ : ∀ t, 0 ≤ Z t)
    (hy : ∀ t, d.y t = (Y t)^4) (hz : ∀ t, d.z t = (Z t)^4)
    (ha : ∀ t, d.a t = CBS*Φ^2*d.y t)
    (hbal : ∀ t, d.yDerivative t / 2 + ν*d.z t = d.stretch t)
    (hgain : ∀ t, d.stretch t ≤ C*(Y t)^2*(Z t)^3) : SignedDepletion d where
  θValue := θ
  hθ0 := theta_strict.1
  hθ1 := theta_strict.2
  balance := hbal
  stretching := by
    intro t
    calc
      d.stretch t ≤ C*(Y t)^2*(Z t)^3 := hgain t
      _ ≤ θ*ν*(Z t)^4 + (CBS*Φ^2)*((Y t)^4)^2 :=
        historical_gain C (Y t) (Z t) hC (hY t) (hZ t) hsmall
      _ = θ*ν*d.z t + d.a t*d.y t := by rw [ha, hy, hz]; ring

/-- An exceptional set of one cell out of twenty can carry a weighted
mass of 100 out of 119. The unweighted 5% alone cannot certify the tail. -/
theorem five_percent_not_weighted_tail :
    (1/20 : ℝ) = δTail ∧ (100 : ℝ)/(100+19) > δTail := by
  norm_num [δTail]

/-- Pointwise directional alignment is insufficient: for the historical
strain diag(2,-1,-1) and axis e₁, transverse components vanish while
the squared normalized positive axial strain is 2/3, not ≤ 1/100.
This is a scalar obstruction, not a PDE counterexample. -/
theorem aligned_strain_obstruction :
    (0 : ℝ)^2 + 0^2 = 0 ∧
    (2 : ℝ)^2 / (2^2+(-1)^2+(-1)^2) = 2/3 ∧
    (1/10 : ℝ)^2 < (2 : ℝ)^2 / (2^2+(-1)^2+(-1)^2) := by
  norm_num

/-- Explicit attainable threshold examples for the historical coefficient.
Neither inequality estimates the actual stretching of an arbitrary flow. -/
theorem gain_threshold_examples :
    (1/50 : ℝ)^4 ≤ 9/25000000 ∧
    ¬ (1/40 : ℝ)^4 ≤ 9/25000000 := by norm_num

/-- Replay the historical differential consumer with the constructed field.
All actual-state assumptions remain visible as input. -/
theorem differential_of_energy_gain
    (d : EnstrophyState) (C : ℝ) (hC : 0 ≤ C)
    (hsmall : C^4 ≤ 9/25000000)
    (Y Z : ℝ → ℝ) (hY : ∀ t, 0 ≤ Y t) (hZ : ∀ t, 0 ≤ Z t)
    (hy : ∀ t, d.y t = (Y t)^4) (hz : ∀ t, d.z t = (Z t)^4)
    (ha : ∀ t, d.a t = CBS*Φ^2*d.y t)
    (hbal : ∀ t, d.yDerivative t / 2 + ν*d.z t = d.stretch t)
    (hgain : ∀ t, d.stretch t ≤ C*(Y t)^2*(Z t)^3) :
    ∀ t, d.yDerivative t + (1/80 : ℝ)*d.z t ≤ 2*d.a t*d.y t := by
  have h := G2_differential d
    (depletion_of_energy_gain d C hC hsmall Y Z hY hZ hy hz ha hbal hgain)
  intro t
  have hh := h t
  change d.yDerivative t + 2*(1-θ)*ν*d.z t ≤ 2*d.a t*d.y t at hh
  rw [theta_exact] at hh
  norm_num [ν] at hh
  linarith only [hh]

end ATK.PerelmanNSFieldReplay

#print axioms ATK.PerelmanNSFieldReplay.tail_iff_weight_dominance
#print axioms ATK.PerelmanNSFieldReplay.tail_of_weight_dominance
#print axioms ATK.PerelmanNSFieldReplay.historical_gain
#print axioms ATK.PerelmanNSFieldReplay.depletion_of_energy_gain
#print axioms ATK.PerelmanNSFieldReplay.G2_differential
#print axioms ATK.PerelmanNSFieldReplay.G1d2_time_integral_bound

#print axioms ATK.PerelmanNSFieldReplay.five_percent_not_weighted_tail
#print axioms ATK.PerelmanNSFieldReplay.aligned_strain_obstruction
#print axioms ATK.PerelmanNSFieldReplay.gain_threshold_examples
#print axioms ATK.PerelmanNSFieldReplay.differential_of_energy_gain
