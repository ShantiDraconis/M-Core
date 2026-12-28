import ATK.PrimeCellFloor.Arithmetic
import Mathlib.Analysis.SpecificLimits.Normed
open Filter Topology
namespace ATK.PrimeCellFloor
open ATK.Conditional.Riemann (DN)
theorem no_o_inverse_square :
    ¬ Tendsto (fun n : ℕ => (n:ℝ)^2 * DN n) atTop (𝓝 0) := by
  intro h
  have hv : ∀ᶠ n : ℕ in atTop, (1:ℝ)/891 ≤ (n:ℝ)^2 * DN n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hh := DN_polynomial_floor m
    push_cast
    linarith
  have : (1:ℝ)/891 ≤ 0 := ge_of_tendsto h hv
  norm_num at this

theorem no_eventual_uniform_relative_gain (a : ℝ) (ha : 0 < a) :
    ¬ (∀ᶠ n : ℕ in atTop, a * DN n ≤ DN n - DN (n+1)) := by
  intro h
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  let B := M+1
  let r := 1-a
  have hr : 0 ≤ r := by
    have h0 := hM M le_rfl
    have hp := ATK.RelacionalDN.DN_pos M
    have hp' := ATK.RelacionalDN.DN_pos (M+1)
    have hm : 0 < r * DN M := by dsimp [r]; nlinarith
    rcases mul_pos_iff.mp hm with hpos | hneg
    · exact hpos.1.le
    · exact False.elim ((not_lt_of_ge hp.le) hneg.2)
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hrec : ∀ j : ℕ, DN (B+j) ≤ r^j := by
    intro j
    induction j with
    | zero => simpa using ATK.RiemannConcrete.DN_le_one B
    | succ j ih =>
      have hh := hM (B+j) (by dsimp [B]; omega)
      have hstep : DN (B+j+1) ≤ r*DN (B+j) := by dsimp [r]; linarith
      rw [Nat.add_succ,pow_succ]
      exact hstep.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left ih hr)
  have hlim : Tendsto (fun j : ℕ => (891:ℝ)*((B:ℝ)+1)^2*((j:ℝ)^2*r^j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr1).const_mul
      ((891:ℝ)*((B:ℝ)+1)^2)
  have hv : ∀ᶠ j : ℕ in atTop, (1:ℝ) ≤ (891:ℝ)*((B:ℝ)+1)^2*((j:ℝ)^2*r^j) := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hb : (0:ℝ) ≤ B := Nat.cast_nonneg _
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hn : 0 < B+j := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hfloor := DN_polynomial_floor m
    have hm' : (m:ℝ)+1 = (B:ℝ)+j := by exact_mod_cast hm.symm
    have hm'' : B+j=m+1 := hm
    rw [hm', ← hm''] at hfloor
    have hsize : (B:ℝ)+j ≤ ((B:ℝ)+1)*j := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hj')]
    have hsize' := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (B:ℝ)+j) hsize 2
    calc
      _ ≤ 891*((B:ℝ)+j)^2*DN (B+j) := hfloor
      _ ≤ 891*((B:ℝ)+j)^2*r^j :=
        mul_le_mul_of_nonneg_left (hrec j) (by positivity)
      _ ≤ 891*(((B:ℝ)+1)*j)^2*r^j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize' (by norm_num))
          (pow_nonneg hr _)
      _ = _ := by ring
  have : (1:ℝ) ≤ 0 := ge_of_tendsto hlim hv
  norm_num at this
#print axioms no_o_inverse_square
#print axioms no_eventual_uniform_relative_gain
end ATK.PrimeCellFloor
