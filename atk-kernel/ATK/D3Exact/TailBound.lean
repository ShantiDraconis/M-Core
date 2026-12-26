import ATK.D3Exact.FullBound
open MeasureTheory Set Filter Topology Finset intervalIntegral
open scoped BigOperators
namespace ExactD3
open ATK.Conditional.Riemann

theorem momentL_nonneg (a d : ℝ) : 0 ≤ a^2/2+a*d/3+d^2/12 := by
  nlinarith [sq_nonneg (a+d/3), sq_nonneg d]
theorem momentR_nonneg (a d : ℝ) : 0 ≤ a^2/2+2*a*d/3+d^2/4 := by
  nlinarith [sq_nonneg (a+2*d/3), sq_nonneg d]

theorem period_shift (k j : ℕ) : intercept (6*k+j) = intercept j := by
  unfold intercept
  rw [Nat.add_mod (6*k) j 2, Nat.add_mod (6*k) j 3, Nat.mul_mod 6 k 2, Nat.mul_mod 6 k 3]
  simp [Nat.mod_mod]

theorem cell_tail_bound (k j : ℕ) (hk : 1 ≤ k) :
    (∫ t in (↑(6*k+j):ℝ)..(↑(6*k+j+1):ℝ), f t) ≤
      (((intercept j : ℝ)^2 + (intercept j : ℝ)*(slope:ℝ) + (slope:ℝ)^2/3)/(6*(k:ℝ))^2) := by
  let n := 6*k+j
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hc := subcell_upper n 0 1 hn (by decide) (by decide)
  have he : (∫ t in (↑n:ℝ)..(↑(n+1):ℝ), f t) ≤ (chord n 0 1:ℝ) := by
    simpa only [Nat.cast_zero, Nat.cast_one, div_one, zero_div, add_zero, zero_add, Nat.cast_add] using hc
  have hn' : (6*(k:ℝ)) ≤ n := by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hk' : 0 < (6*(k:ℝ)) := by
    have hpos : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
    linarith
  let a : ℝ := intercept j
  let d : ℝ := slope
  have hch : (chord n 0 1:ℝ) =
      (a^2/2+a*d/3+d^2/12)/(n:ℝ)^2 +
      (a^2/2+2*a*d/3+d^2/4)/((n:ℝ)+1)^2 := by
    push_cast [chord]
    norm_num only [Nat.cast_zero,Nat.cast_one,div_one,one_div, inv_one, mul_one,one_mul,mul_zero,zero_mul,add_zero]
    rw [show n = 6*k+j from rfl, period_shift]
  calc
    _ ≤ (chord n 0 1:ℝ) := he
    _ = _ := hch
    _ ≤ (a^2/2+a*d/3+d^2/12)/(6*(k:ℝ))^2 +
      (a^2/2+2*a*d/3+d^2/4)/(6*(k:ℝ))^2 := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (momentL_nonneg a d) (by positivity)
          (pow_le_pow_left₀ hk'.le hn' 2)
      · exact div_le_div_of_nonneg_left (momentR_nonneg a d) (by positivity)
          (pow_le_pow_left₀ hk'.le (by linarith) 2)
    _ = _ := by rw [← add_div]; congr 1; dsimp [a,d]; ring

theorem period_tail_bound (k : ℕ) (hk : 1 ≤ k) :
    (∫ t in (6*(k:ℝ))..(6*((k:ℝ)+1)), f t) ≤
      (periodSquare:ℝ)/(6*(k:ℝ))^2 := by
  let z : ℕ → ℝ := fun j => 6*(k:ℝ)+j
  have hpart := sum_integral_adjacent_intervals (f:=f) (a:=z) (n:=6)
    (fun j hj => intF (by dsimp [z]; positivity) (by dsimp [z]; push_cast; linarith))
  have hz0 : z 0 = 6*(k:ℝ) := by simp [z]
  have hz6 : z 6 = 6*((k:ℝ)+1) := by dsimp [z]; norm_num; ring
  rw [hz0,hz6] at hpart
  rw [← hpart]
  calc
    _ ≤ ∑ j ∈ Finset.range 6,
       (((intercept j : ℝ)^2+(intercept j : ℝ)*(slope:ℝ)+(slope:ℝ)^2/3)/(6*(k:ℝ))^2) := by
       apply Finset.sum_le_sum
       intro j hj
       have hh := cell_tail_bound k j hk
       push_cast at hh ⊢
       simpa only [z,Nat.cast_add,Nat.cast_one,add_assoc] using hh
    _ = _ := by
      rw [← Finset.sum_div]
      unfold periodSquare
      rw [list_sum_range_eq_finset]
      push_cast
      rfl
#print axioms period_tail_bound
end ExactD3
