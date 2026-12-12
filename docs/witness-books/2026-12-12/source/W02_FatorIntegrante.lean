import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Set
namespace ShantiDraconis.W02

theorem factor_bound
    {T : ℝ} (hT : 0 < T) {E A e a : ℝ → ℝ}
    (hE : ContinuousOn E (Ico 0 T))
    (hA : ContinuousOn A (Ico 0 T))
    (hA0 : A 0 = 0)
    (hdE : ∀ t ∈ interior (Ico 0 T), HasDerivAt E (e t) t)
    (hdA : ∀ t ∈ interior (Ico 0 T), HasDerivAt A (a t) t)
    (hineq : ∀ t ∈ interior (Ico 0 T), e t ≤ a t * E t) :
    ∀ t ∈ Ico 0 T, E t ≤ E 0 * Real.exp (A t) := by
  let F := fun t => E t * Real.exp (-A t)
  have hF : ContinuousOn F (Ico 0 T) :=
    hE.mul (Real.continuous_exp.comp_continuousOn hA.neg)
  have hD : ∀ t ∈ interior (Ico 0 T),
      HasDerivAt F ((e t - a t * E t) * Real.exp (-A t)) t := by
    intro t ht
    convert (hdE t ht).mul (hdA t ht).neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  have hanti : AntitoneOn F (Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hF
      (fun t ht => (hD t ht).hasDerivWithinAt) ?_
    intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hineq t ht)) (Real.exp_pos _).le
  intro t ht
  have hbase : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hh : F t ≤ E 0 := by simpa [F, hA0] using hanti hbase ht ht.1
  calc
    E t = F t * Real.exp (A t) := by simp [F, mul_assoc, ← Real.exp_add]
    _ ≤ E 0 * Real.exp (A t) := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

theorem uniform_bound
    {T : ℝ} (hT : 0 < T) {E A e a : ℝ → ℝ} {K : ℝ}
    (hE : ContinuousOn E (Ico 0 T))
    (hA : ContinuousOn A (Ico 0 T))
    (hA0 : A 0 = 0) (hE0 : 0 ≤ E 0)
    (hdE : ∀ t ∈ interior (Ico 0 T), HasDerivAt E (e t) t)
    (hdA : ∀ t ∈ interior (Ico 0 T), HasDerivAt A (a t) t)
    (hineq : ∀ t ∈ interior (Ico 0 T), e t ≤ a t * E t)
    (hK : ∀ t ∈ Ico 0 T, A t ≤ K) :
    ∃ B : ℝ, ∀ t ∈ Ico 0 T, E t ≤ B := by
  refine ⟨E 0 * Real.exp K, fun t ht => ?_⟩
  exact (factor_bound hT hE hA hA0 hdE hdA hineq t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hK t ht)) hE0)

theorem of_enstrophy_balance
    {T ν : ℝ} (hT : 0 < T) (hν : 0 ≤ ν) {E A e s d : ℝ → ℝ} {K : ℝ}
    (hE : ContinuousOn E (Ico 0 T))
    (hA : ContinuousOn A (Ico 0 T))
    (hA0 : A 0 = 0) (hE0 : 0 ≤ E 0)
    (hdE : ∀ t ∈ interior (Ico 0 T), HasDerivAt E (e t) t)
    (hdA : ∀ t ∈ interior (Ico 0 T), HasDerivAt A (2 * s t) t)
    (hd : ∀ t ∈ interior (Ico 0 T), 0 ≤ d t)
    (hbalance : ∀ t ∈ interior (Ico 0 T), e t / 2 + ν * d t ≤ s t * E t)
    (hK : ∀ t ∈ Ico 0 T, A t ≤ K) :
    ∃ B : ℝ, ∀ t ∈ Ico 0 T, E t ≤ B := by
  refine uniform_bound hT hE hA hA0 hE0 hdE (a := fun t => 2 * s t) hdA ?_ hK
  intro t ht
  have hh := sub_nonneg.mpr (hbalance t ht)
  have hnd := mul_nonneg hν (hd t ht)
  change e t ≤ 2 * s t * E t
  linarith

end ShantiDraconis.W02
#print axioms ShantiDraconis.W02.factor_bound
#print axioms ShantiDraconis.W02.uniform_bound
#print axioms ShantiDraconis.W02.of_enstrophy_balance
