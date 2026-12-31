import ATK.BDGlobalScale20261231
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace ATK.BDMobiusArithmetic

theorem globalA0_pair_prefix (n : ℕ) :
    (∑ j ∈ Finset.range (2*n), directionTerm 0 j) =
    (_root_.harmonic (2*n):ℝ) - (_root_.harmonic n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [_root_.harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    unfold directionTerm squareWave reciprocalWeight
    have hodd : (1+2*n)/1%2 = 1 := by omega
    have heven : (1+(2*n+1))/1%2 = 0 := by omega
    rw [hodd,heven]
    push_cast
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    have hn1 : 1+2*(n:ℝ) ≠ 0 := by positivity
    have hn2 : 1+2*(n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    <;> ring

open Filter Topology in
/-- The exact normalization constant of the real native two-correction
direction is log 2, obtained from the entire harmonic difference. -/
theorem globalA0_log_two : globalA 0 = Real.log 2 := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨b, fun n hn => by omega⟩
  have hsum := (direction_summable 0).hasSum.tendsto_sum_nat.comp ht
  have h := ((Real.tendsto_harmonic_sub_log.comp ht).sub Real.tendsto_harmonic_sub_log).add
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.log 2) atTop (𝓝 (Real.log 2)))
  have h' : Tendsto (fun n : ℕ => (_root_.harmonic (2*n):ℝ)-(_root_.harmonic n:ℝ))
      atTop (𝓝 (Real.log 2)) := by
    simp only [sub_self, zero_add] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (show n≠0 by omega))]
    ring
  change Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (2*n), directionTerm 0 j) atTop (𝓝 (globalA 0)) at hsum
  simp_rw [globalA0_pair_prefix] at hsum
  exact tendsto_nhds_unique hsum h'

theorem globalA_log_two (N : ℕ) :
    globalA N = Real.log 2 / ((N:ℝ)+1) := by
  rw [globalA_exact_ratio, globalA0_log_two]

/-- Exact full-series improvement with the normalization evaluated
independently, retaining the native cross-energy. -/
theorem native_DN_log_two (N : ℕ) :
    ATK.Conditional.Riemann.DN (2*(N+1)) ≤
    ATK.Conditional.Riemann.residualSq (N+1) (corrected N) -
      (((N:ℝ)+1)*globalB N^2)/Real.log 2 := by
  rw [← globalA0_log_two]
  exact native_DN_common_scale N

#print axioms globalA0_pair_prefix
#print axioms globalA0_log_two
#print axioms globalA_log_two
#print axioms native_DN_log_two
end ATK.BDMobiusArithmetic
