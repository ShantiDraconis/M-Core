import ATK.HGProduto
import ATK.HGNucleo

/-!
# Hadamard geral, parte 4: o teorema

**`hadamard`**: se `f` é inteira, `f(0) ≠ 0` e `‖f(z)‖ ≤ A·e^{B(1+‖z‖)^{3/2}}`, então
`f(z) = e^{a + bz}·∏'_{(ρ,j)} E1(z/ρ)` (gênero ≤ 1), com `e^a = f(0)`.
-/

open Complex Set Filter Topology Metric
open scoped Real

namespace ATK.HG

open ATK.ZeroClasses.Canonico ATK.ZeroClasses.CanonicoInteira ATK.ZeroClasses.Hadamard

variable {f : ℂ → ℂ}

theorem ordemNat_pos (h : Ordem32 f) {w : ℂ} (hw : f w = 0) : 1 ≤ analyticOrderNatAt f w := by
  have h1 : analyticOrderAt f w ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨h.diff.analyticAt w, hw⟩
  have h2 := Nat.cast_analyticOrderNatAt (ordem_ne_top h w)
  rw [← h2] at h1
  have : analyticOrderNatAt f w ≠ 0 := by exact_mod_cast h1
  omega

/-- Os zeros numa bola são finitos. -/
theorem zeros_bola_finito (h : Ordem32 f) (R : ℝ) : (Zf f ∩ closedBall (0 : ℂ) R).Finite := by
  classical
  obtain ⟨A, B, hA, hB, hcr⟩ := h.cresc
  set R' := max R 1 with hR'
  have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine Set.Finite.subset ?_ (Set.inter_subset_inter_right _ (closedBall_subset_closedBall (le_max_left R 1)))
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊L f A B R'⌋₊ + 1)
  have hJ := jensen_bola h hcr hR'0 s (fun w hw => (hs hw).2)
  have hge : (s.card : ℝ) ≤ ∑ w ∈ s, (analyticOrderNatAt f w : ℝ) := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_le_sum fun w hw => ?_
    exact_mod_cast ordemNat_pos h (hs hw).1
  rw [hcard] at hge
  push_cast at hge
  have := Nat.lt_floor_add_one (L f A B R')
  linarith

theorem posLog_le_of {x A X : ℝ} (hx : 0 ≤ x) (hA : 0 < A) (hX : 0 ≤ X) (h : x ≤ A * Real.exp X) :
    log⁺ x ≤ |Real.log A| + X := by
  rw [Real.posLog_def]
  refine max_le (by positivity) ?_
  beta_reduce
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; positivity
  · calc Real.log x ≤ Real.log (A * Real.exp X) := Real.log_le_log h0 h
      _ = Real.log A + X := by rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ |Real.log A| + X := by linarith [le_abs_self (Real.log A)]

/-- **Hadamard (ordem ≤ 3/2, gênero ≤ 1)**: `f(z) = e^{a + bz}·P_f(z)`. -/
theorem hadamard (h : Ordem32 f) : ∃ a b : ℂ, ∀ z, f z = cexp (a + b * z) * Pf f z := by
  obtain ⟨F, hF, hF0, hfF⟩ := existe_quociente h.diff (Pf_differentiable h)
    (fun z => (ordem_Pf_eq h z).symm) (ordem_Pf_ne_top h)
  obtain ⟨g, hg, hFg⟩ := existe_log hF hF0
  obtain ⟨A, B, hA, hB, hcr⟩ := h.cresc
  set K := max (|Real.log A| + 4 * B) (3 * S74 f) with hK
  have hS := S74_nonneg (f := f)
  have hN : Nucleo f (Pf f) g K := by
    refine ⟨h.diff, Pf_differentiable h, hg, fun z => by rw [hfF z, hFg z], Pf_zero, fun R => ?_,
      le_trans (by positivity) (le_max_right _ _), fun z hz => ?_, fun z => ?_⟩
    · refine ((zeros_bola_finito h R).subset ?_).countable
      intro z hz
      refine ⟨by_contra fun hn => Pf_ne_zero h hn hz.1, hz.2⟩
    · have hz1 : (1 : ℝ) ≤ ‖z‖ := by linarith
      have hX : 0 ≤ B * (1 + ‖z‖) ^ (3 / 2 : ℝ) := mul_nonneg hB (Real.rpow_nonneg (by positivity) _)
      have h1 := posLog_le_of (norm_nonneg _) hA hX (hcr z)
      have hp1 : (1 + ‖z‖) ^ (3 / 2 : ℝ) ≤ (2 * ‖z‖) ^ (7 / 4 : ℝ) := by
        calc (1 + ‖z‖) ^ (3 / 2 : ℝ) ≤ (1 + ‖z‖) ^ (7 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ ≤ (2 * ‖z‖) ^ (7 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have hp2 : (2 * ‖z‖) ^ (7 / 4 : ℝ) ≤ 4 * ‖z‖ ^ (7 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
        have : (2 : ℝ) ^ (7 / 4 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at this
        exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (norm_nonneg _) _)
      have hr1 : (1 : ℝ) ≤ ‖z‖ ^ (7 / 4 : ℝ) := Real.one_le_rpow hz1 (by norm_num)
      have hla : |Real.log A| ≤ |Real.log A| * ‖z‖ ^ (7 / 4 : ℝ) :=
        le_mul_of_one_le_right (abs_nonneg _) hr1
      have hK1 : |Real.log A| + 4 * B ≤ K := le_max_left _ _
      have hr0 : 0 ≤ ‖z‖ ^ (7 / 4 : ℝ) := by linarith
      calc log⁺ ‖f z‖ ≤ |Real.log A| + B * (1 + ‖z‖) ^ (3 / 2 : ℝ) := h1
        _ ≤ |Real.log A| * ‖z‖ ^ (7 / 4 : ℝ) + B * (4 * ‖z‖ ^ (7 / 4 : ℝ)) := by
            gcongr
            exact hp1.trans hp2
        _ = (|Real.log A| + 4 * B) * ‖z‖ ^ (7 / 4 : ℝ) := by ring
        _ ≤ K * ‖z‖ ^ (7 / 4 : ℝ) := mul_le_mul_of_nonneg_right hK1 hr0
    · have := posLog_Pf_le h z
      have hr0 : 0 ≤ ‖z‖ ^ (7 / 4 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      calc log⁺ ‖Pf f z‖ ≤ 3 * ‖z‖ ^ (7 / 4 : ℝ) * S74 f := this
        _ = 3 * S74 f * ‖z‖ ^ (7 / 4 : ℝ) := by ring
        _ ≤ K * ‖z‖ ^ (7 / 4 : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hr0
  refine ⟨g 0, deriv g 0, fun z => ?_⟩
  rw [hfF z, hFg z, g_afim' hN z]
  ring

end ATK.HG

#print axioms ATK.HG.zeros_bola_finito
#print axioms ATK.HG.hadamard
