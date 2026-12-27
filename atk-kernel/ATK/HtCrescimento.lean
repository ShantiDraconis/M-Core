import ATK.DeBruijnNewman

/-!
# Crescimento de `H_t`: `‖H_t(z)‖ ≤ 160·e^{t² + 3}·e^{(1 + ‖z‖)^{3/2}}` (ordem ≤ 3/2 < 2)

Base de N5/N7 (fatoração de Hadamard de `H_t` para `t` qualquer). A cota `peso_cota` de
`ATK.DeBruijnNewman` dá só `e^{‖z‖²}` (ordem 2, insuficiente para gênero ≤ 1); aqui
`e^{2u} ≥ (2/3)u⁴` dá o expoente `3/2`.
-/

open Complex Filter Topology Metric Set MeasureTheory

namespace ATK.HtCrescimento

open ATK.DBN ATK.XiCresc ATK.XiPhi

/-- `yu − u⁴/2 ≤ (1+y)·√(1+y)` (`y, u ≥ 0`). -/
theorem yu_le {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) :
    y * u - u ^ 4 / 2 ≤ (1 + y) * Real.sqrt (1 + y) := by
  set s := Real.sqrt (1 + y) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  rcases le_total u s with h | h
  · have : y * u ≤ y * s := mul_le_mul_of_nonneg_left h hy
    nlinarith [pow_nonneg hu 4]
  · -- `u³ ≥ s³ = (1+y)s ≥ 2y`
    have h3 : s ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hs0 h 3
    have h2y : 2 * y ≤ s ^ 3 := by
      have : s ^ 3 = (1 + y) * s := by rw [pow_succ, hs2]
      rw [this]
      nlinarith [sq_nonneg (s - 4 / 3), sq_nonneg (s - 1)]
    have : 2 * y * u ≤ u ^ 4 := by nlinarith
    nlinarith [mul_nonneg hy hs0, mul_nonneg (by linarith : (0:ℝ) ≤ 1 + y) hs0]

/-- O expoente: `u/2 − (3/2)e^{2u} + tu² + yu ≤ t² + 3 + (1+y)√(1+y) − u`. -/
theorem expoente {t y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) :
    u / 2 - 3 / 2 * Real.exp (2 * u) + t * u ^ 2 + y * u ≤
      t ^ 2 + 3 + (1 + y) * Real.sqrt (1 + y) - u := by
  have h4 : (2 * u) ^ 4 / 24 ≤ Real.exp (2 * u) := by
    have := Real.pow_div_factorial_le_exp (2 * u) (by linarith) 4
    simpa [Nat.factorial] using this
  have h4' : u ^ 4 ≤ 3 / 2 * Real.exp (2 * u) := by nlinarith
  have hyu := yu_le hy hu
  have ht : t * u ^ 2 ≤ u ^ 4 / 4 + t ^ 2 := by nlinarith [sq_nonneg (u ^ 2 / 2 - t)]
  have hu3 : 3 / 2 * u ≤ u ^ 4 / 4 + 3 := by
    rcases le_total u 2 with h | h
    · nlinarith [pow_nonneg hu 4]
    · nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 3]
  linarith

theorem peso_cota' {t y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) :
    |peso t u| * Real.exp (y * u) ≤
      160 * Real.exp (t ^ 2 + 3 + (1 + y) * Real.sqrt (1 + y)) * Real.exp (-u) := by
  unfold peso
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (t * u ^ 2) * |Phi u| * Real.exp (y * u)
      ≤ Real.exp (t * u ^ 2) * (160 * Real.exp (u / 2 - 3 / 2 * Real.exp (2 * u))) *
          Real.exp (y * u) := by
        gcongr
        exact Phi_cota hu
    _ = 160 * Real.exp (u / 2 - 3 / 2 * Real.exp (2 * u) + t * u ^ 2 + y * u) := by
        rw [Real.exp_add, Real.exp_add]
        ring
    _ ≤ 160 * Real.exp (t ^ 2 + 3 + (1 + y) * Real.sqrt (1 + y) - u) := by
        gcongr
        exact expoente hy hu
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- **Crescimento de `H_t`**: `‖H_t(z)‖ ≤ 160·e^{t²+3}·e^{(1+‖z‖)√(1+‖z‖)}`. -/
theorem norm_H_le (t : ℝ) (z : ℂ) :
    ‖H t z‖ ≤ 160 * Real.exp (t ^ 2 + 3 + (1 + ‖z‖) * Real.sqrt (1 + ‖z‖)) := by
  set C := 160 * Real.exp (t ^ 2 + 3 + (1 + ‖z‖) * Real.sqrt (1 + ‖z‖)) with hC
  have hb : ∀ u ∈ Ioi (0 : ℝ), ‖(peso t u : ℂ) * Complex.cos (z * u)‖ ≤ C * Real.exp (-u) := by
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hc : ‖Complex.cos (z * u)‖ ≤ Real.exp (‖z‖ * u) := by
      refine (norm_cos_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
    calc |peso t u| * ‖Complex.cos (z * u)‖ ≤ |peso t u| * Real.exp (‖z‖ * u) :=
          mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ ≤ _ := peso_cota' (norm_nonneg z) hu0
  calc ‖H t z‖ ≤ ∫ u in Ioi (0 : ℝ), C * Real.exp (-u) := by
        unfold H
        refine norm_integral_le_of_norm_le (ATK.XiPhi.integrableOn_exp_neg_mul C) ?_
        exact ae_restrict_of_forall_mem measurableSet_Ioi hb
    _ = C := by
        rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

end ATK.HtCrescimento

#print axioms ATK.HtCrescimento.norm_H_le
