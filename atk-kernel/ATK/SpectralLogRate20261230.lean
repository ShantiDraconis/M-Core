import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Filter Topology
namespace ATK.SpectralLogRate

/-- Quantitative logarithmic squeeze for a positive Laplace transform.
A positive mass bound below every lambda+epsilon and a total-mass upper
bound are sufficient. Establishing these from a genuine spectral measure
is a separate transport; no operator or gap is assumed here. -/
theorem spectral_log_rate_of_bounds (F : ℝ → ℝ) (ell A : ℝ) (hA : 0<A)
    (hpos : ∀ t : ℝ, 0<t → 0<F t)
    (hupper : ∀ t : ℝ, 0<t → F t ≤ A*Real.exp (-ell*t))
    (hlower : ∀ ε : ℝ, 0<ε → ∃ B:ℝ, 0<B ∧ ∀ t:ℝ, 0<t →
      B*Real.exp (-(ell+ε)*t) ≤ F t) :
    Tendsto (fun t : ℝ => -(Real.log (F t))/t) atTop (𝓝 ell) := by
  have hdiv (c : ℝ) : Tendsto (fun t : ℝ => c/t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul c
  have hlow (t : ℝ) (ht : 0<t) : ell-Real.log A/t ≤ -(Real.log (F t))/t := by
    have hlog := (Real.log_le_log_iff (hpos t ht) (mul_pos hA (Real.exp_pos _))).mpr (hupper t ht)
    rw [Real.log_mul hA.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
    have h := (le_div_iff₀ ht).mpr (show (ell-Real.log A/t)*t ≤ -Real.log (F t) by
      rw [sub_mul,div_mul_cancel₀ _ ht.ne']
      linarith)
    exact h
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    have hlim : Tendsto (fun t : ℝ => ell-Real.log A/t) atTop (𝓝 ell) := by
      simpa using (tendsto_const_nhds.sub (hdiv (Real.log A)))
    filter_upwards [(tendsto_order.1 hlim).1 a ha, eventually_gt_atTop (0:ℝ)] with t h₁ ht
    exact h₁.trans_le (hlow t ht)
  · intro b hb
    let ε := (b-ell)/2
    have he : 0<ε := by dsimp [ε];linarith
    obtain ⟨B,hB,hBbound⟩ := hlower ε he
    have hu (t : ℝ) (ht : 0<t) : -(Real.log (F t))/t ≤ ell+ε-Real.log B/t := by
      have hh := (Real.log_le_log_iff (mul_pos hB (Real.exp_pos _)) (hpos t ht)).mpr (hBbound t ht)
      rw [Real.log_mul hB.ne' (Real.exp_pos _).ne', Real.log_exp] at hh
      apply (div_le_iff₀ ht).mpr
      rw [sub_mul, div_mul_cancel₀ _ ht.ne']
      linarith
    have hlim : Tendsto (fun t : ℝ => ell+ε-Real.log B/t) atTop (𝓝 (ell+ε)) := by
      simpa using (tendsto_const_nhds.sub (hdiv (Real.log B)))
    have hlt : ell+ε<b := by dsimp [ε];linarith
    filter_upwards [(tendsto_order.1 hlim).2 b hlt, eventually_gt_atTop (0:ℝ)] with t h₁ ht
    exact (hu t ht).trans_lt h₁

#print axioms spectral_log_rate_of_bounds
end ATK.SpectralLogRate
