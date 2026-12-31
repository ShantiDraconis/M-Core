import ATK.D256Tail.PrefixCoprimeGrouping
open Finset MeasureTheory intervalIntegral
namespace ATK.D256Tail
set_option maxHeartbeats 0

noncomputable def logGrid (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (2*k-1), Real.log ((j+1:ℕ):ℝ)) -
   ((2*k-1:ℕ):ℝ)*Real.log ((2*k:ℕ):ℝ)

noncomputable def rationalGrid (h k : ℕ) : ℝ :=
    ∑ j ∈ Finset.range (2*k-1), (k:ℝ)*((h*(j+1)/k:ℕ):ℝ)/((j+1:ℕ):ℝ)

theorem prefixEndC (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    jumpC h k (2*(h*k)-1)=4*(h:ℝ)*k-h-k := by
  unfold jumpC
  rw [two_period_div_pred h k hh hk,show (2*(h*k)-1)/k = 2*h-1 by rw [Nat.mul_comm h k]; exact two_period_div_pred k h hk hh]
  rw [Nat.cast_sub (by omega : 1≤2*k),Nat.cast_sub (by omega : 1≤2*h)]
  push_cast
  ring

theorem prefixEndD (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    jumpD h k (2*(h*k)-1)=((2*(h:ℝ)-1)*(2*(k:ℝ)-1)) := by
  unfold jumpD
  rw [two_period_div_pred h k hh hk,show (2*(h*k)-1)/k = 2*h-1 by rw [Nat.mul_comm h k]; exact two_period_div_pred k h hk hh]
  rw [Nat.cast_sub (by omega : 1≤2*k),Nat.cast_sub (by omega : 1≤2*h)]
  push_cast
  ring

theorem log_jump_grid (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    (∑ j ∈ Finset.range (2*k-1), (h:ℝ)*Real.log ((h*(j+1):ℕ):ℝ)) =
     (h:ℝ)*(((2*k-1:ℕ):ℝ)*Real.log (h:ℝ) + ∑ j ∈ Finset.range (2*k-1), Real.log ((j+1:ℕ):ℝ)) := by
  have he : (∑ j ∈ Finset.range (2*k-1), (h:ℝ)*Real.log ((h*(j+1):ℕ):ℝ)) =
      ∑ j ∈ Finset.range (2*k-1), (h:ℝ)*(Real.log (h:ℝ)+Real.log ((j+1:ℕ):ℝ)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  rw [he]
  simp_rw [mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [←Finset.mul_sum]
  ring

/-- Prefix numerator as two logarithmic grids and two rational grids. -/
theorem prefix_coprime_grid (h k : ℕ) (hh : 0<h) (hk : 0<k) (hc : Nat.Coprime h k) :
    (∫ u in (0:ℝ)..2, profile h k (h*k) u/u^2) =
      2*(h:ℝ)*k - (2*(h:ℝ)-1)*(2*(k:ℝ)-1)/2 - 1 +
      (h:ℝ)*logGrid k + (k:ℝ)*logGrid h + rationalGrid h k + rationalGrid k h := by
  have hp : (0:ℝ)<(h:ℝ)*k := by positivity
  rw [prefix_telescoped h k hh hk,prefix_jump_group h k hh hk hc,prefixEndC h k hh hk,prefixEndD h k hh hk]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,log_jump_grid h k hh hk,log_jump_grid k h hk hh]
  unfold logGrid rationalGrid prefixL prefixR
  rw [Nat.cast_sub (by omega : 1≤2*k),Nat.cast_sub (by omega : 1≤2*h)]
  push_cast
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hp.ne', Real.log_mul (by positivity : (h:ℝ)≠0) (by positivity : (k:ℝ)≠0)]
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (h:ℝ)≠0),
      Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (k:ℝ)≠0)]
  field_simp
  <;> ring

#print axioms prefix_coprime_grid
end ATK.D256Tail
