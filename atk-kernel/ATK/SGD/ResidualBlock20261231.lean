import ATK.GramSchur

/-! Exact finite rational bound for the concrete Báez–Duarte defect.
This module does not assert divergence of the concrete capture sequence. -/
namespace ATK.SGD.ResidualBlock
open scoped BigOperators

theorem capture_rational_bound (D C : ℕ → ℝ) (hD : 0 ≤ D 0)
    (hC : ∀ n, 0 ≤ C n ∧ C n ≤ 1)
    (hrec : ∀ n, D (n+1) = D n * (1-C n)) (n : ℕ) :
    D n ≤ D 0 / (1 + ∑ j ∈ Finset.range n, C j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let S : ℝ := ∑ j ∈ Finset.range n, C j
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => (hC j).1
    have h1 : 0 < 1+S := by linarith
    have h2 : 0 < 1+S+C n := by linarith [(hC n).1]
    have hfrac : (1-C n)/(1+S) ≤ 1/(1+S+C n) := by
      apply (div_le_div_iff₀ h1 h2).mpr
      nlinarith [mul_nonneg hS (hC n).1, sq_nonneg (C n)]
    rw [Finset.sum_range_succ]
    rw [← add_assoc]
    change D (n+1) ≤ D 0 / (1+S+C n)
    change D n ≤ D 0 / (1+S) at ih
    calc
      D (n+1) = D n * (1-C n) := hrec n
      _ ≤ (D 0/(1+S))*(1-C n) :=
        mul_le_mul_of_nonneg_right ih (by linarith [(hC n).2])
      _ = D 0*((1-C n)/(1+S)) := by ring
      _ ≤ D 0*(1/(1+S+C n)) := mul_le_mul_of_nonneg_left hfrac hD
      _ = D 0/(1+S+C n) := by ring

open ATK.Conditional.Riemann ATK.GramSchur

theorem native_DN_block_rational_bound (K : ℕ → ℕ) (hK : Monotone K) (n : ℕ) :
    DN (K n) ≤ DN (K 0) / (1 + ∑ j ∈ Finset.range n, blockLoss K j) := by
  apply capture_rational_bound (fun j => DN (K j)) (blockLoss K)
  · exact (ATK.RelacionalDN.DN_pos _).le
  · intro j
    refine ⟨blockLoss_nonneg K hK j, ?_⟩
    unfold blockLoss
    have h := div_nonneg (ATK.RelacionalDN.DN_pos (K (j+1))).le
      (ATK.RelacionalDN.DN_pos (K j)).le
    linarith
  · intro j
    rw [blockLoss_step, mul_comm]

/-- Positive weights preserve the component-wise upper estimates without
allowing cancellation between distinct nonnegative residual coordinates. -/
theorem weighted_finite_contraction {ι : Type*} (s : Finset ι)
    (w d d' : ι → ℝ) (A : ι → ι → ℝ) (η : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hd : ∀ j ∈ s, 0 ≤ d j)
    (hstep : ∀ i ∈ s, d' i ≤ ∑ j ∈ s, A i j * d j)
    (hcol : ∀ j ∈ s, ∑ i ∈ s, w i * A i j ≤ (1-η)*w j) :
    (∑ i ∈ s, w i*d' i) ≤ (1-η)*(∑ i ∈ s, w i*d i) := by
  calc
    (∑ i ∈ s, w i*d' i) ≤ ∑ i ∈ s, w i*(∑ j ∈ s, A i j*d j) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hstep i hi) (hw i hi)
    _ = ∑ j ∈ s, (∑ i ∈ s, w i*A i j)*d j := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ j ∈ s, ((1-η)*w j)*d j :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hcol j hj) (hd j hj)
    _ = (1-η)*(∑ i ∈ s, w i*d i) := by
      simp only [Finset.mul_sum, mul_assoc]

#print axioms capture_rational_bound
#print axioms native_DN_block_rational_bound
#print axioms weighted_finite_contraction
end ATK.SGD.ResidualBlock
