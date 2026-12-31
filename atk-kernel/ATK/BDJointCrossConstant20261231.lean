import ATK.BDJointCrossScale20261231
import Mathlib.Analysis.Real.Pi.Leibniz

namespace ATK.BDMobiusArithmetic

/-- A finite four-cell identity, without asymptotic replacement of any
term; the complete full-series constant follows by the two limits. -/
theorem mutual_zero_four_prefix (m : ℕ) :
    2*(∑ j ∈ Finset.range (4*m), mutualTerm 0 j) =
      (∑ j ∈ Finset.range (4*m), directionTerm 0 j) -
      (∑ j ∈ Finset.range (2*m), (-1:ℝ)^j/(2*(j:ℝ)+1)) +
      (∑ j ∈ Finset.range (2*m), directionTerm 0 j)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4*(m+1)=4*m+1+1+1+1 by omega,
      show 2*(m+1)=2*m+1+1 by omega]
    simp only [Finset.sum_range_succ]
    rw [mul_add,mul_add,mul_add,mul_add,ih]
    -- All new terms are the four explicit cells and two odd reciprocals.
    have h0 : squareWave 0 (1+4*m)=1 := by unfold squareWave; norm_num <;> omega
    have h1 : squareWave 0 (1+(4*m+1))=0 := by unfold squareWave; norm_num <;> omega
    have h2 : squareWave 0 (1+(4*m+1+1))=1 := by unfold squareWave; norm_num <;> omega
    have h3 : squareWave 0 (1+(4*m+1+1+1))=0 := by unfold squareWave; norm_num <;> omega
    have hh0 : squareWave 1 (1+4*m)=0 := by unfold squareWave; norm_num <;> omega
    have hh1 : squareWave 1 (1+(4*m+1))=1 := by unfold squareWave; norm_num <;> omega
    have hh2 : squareWave 1 (1+(4*m+1+1))=1 := by unfold squareWave; norm_num <;> omega
    have hh3 : squareWave 1 (1+(4*m+1+1+1))=0 := by unfold squareWave; norm_num <;> omega
    have h4 : squareWave 0 (1+2*m)=1 := by unfold squareWave; norm_num <;> omega
    have h5 : squareWave 0 (1+(2*m+1))=0 := by unfold squareWave; norm_num <;> omega
    unfold mutualTerm directionTerm
    norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub]
    rw [h0,h1,h2,h3,hh0,hh1,hh2,hh3,h4,h5]
    unfold reciprocalWeight
    have hp : (-1:ℝ)^(2*m)=1 := by rw [pow_mul]; norm_num
    have hp' : (-1:ℝ)^(2*m+1) = -1 := by rw [pow_succ,hp]; norm_num
    rw [hp,hp']
    norm_num
    push_cast
    have hA : 1+4*(m:ℝ)≠0 := by positivity
    have hB : 1+4*(m:ℝ)+1≠0 := by positivity
    have hC : 1+4*(m:ℝ)+1+1≠0 := by positivity
    have hD : 1+4*(m:ℝ)+1+1+1≠0 := by positivity
    have hE : 1+2*(m:ℝ)≠0 := by positivity
    have hF : 1+2*(m:ℝ)+1≠0 := by positivity
    field_simp
    <;> ring

open Filter Topology in
theorem mutualA0_exact : mutualA 0 = 3*Real.log 2/4-Real.pi/8 := by
  have h4 : Tendsto (fun m : ℕ => 4*m) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨b,fun m hm => by omega⟩
  have h2 : Tendsto (fun m : ℕ => 2*m) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨b,fun m hm => by omega⟩
  have hL := ((mutual_summable 0).hasSum.tendsto_sum_nat.comp h4).const_mul 2
  have hA := (direction_summable 0).hasSum.tendsto_sum_nat.comp h4
  have hB := Real.tendsto_sum_pi_div_four.comp h2
  have hC := ((direction_summable 0).hasSum.tendsto_sum_nat.comp h2).div_const 2
  have hR := (hA.sub hB).add hC
  change Tendsto (fun m : ℕ => 2*(∑ j ∈ Finset.range (4*m), mutualTerm 0 j)) atTop (𝓝 (2*mutualA 0)) at hL
  simp_rw [mutual_zero_four_prefix] at hL
  change Tendsto (fun m : ℕ =>
      (∑ j ∈ Finset.range (4*m), directionTerm 0 j) -
      (∑ j ∈ Finset.range (2*m), (-1:ℝ)^j/(2*(j:ℝ)+1)) +
      (∑ j ∈ Finset.range (2*m), directionTerm 0 j)/2) atTop
    (𝓝 (globalA 0-Real.pi/4+globalA 0/2)) at hR
  have heq := tendsto_nhds_unique hL hR
  rw [globalA0_log_two] at heq
  linarith

theorem mutualA_exact (N : ℕ) :
    mutualA N = (3*Real.log 2/4-Real.pi/8)/((N:ℝ)+1) := by
  rw [mutual_scale_ratio,mutualA0_exact]

theorem jointSchur_closed_form (N : ℕ) :
    jointSchur N = (Real.log 2/2-(3*Real.log 2/4-Real.pi/8)^2/Real.log 2)/((N:ℝ)+1) := by
  unfold jointSchur
  rw [mutualA_exact, secondA_exact,globalA_log_two]
  have hN : (N:ℝ)+1≠0 := by positivity
  have hL : Real.log 2≠0 := (Real.log_pos (by norm_num)).ne'
  field_simp

#print axioms mutual_zero_four_prefix
#print axioms mutualA0_exact
#print axioms mutualA_exact
#print axioms jointSchur_closed_form
end ATK.BDMobiusArithmetic
