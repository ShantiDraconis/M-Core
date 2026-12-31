import ATK.D256Tail.PrefixGlobalGrouping
open Finset MeasureTheory intervalIntegral
namespace ATK.D256Tail
set_option maxHeartbeats 0

def prefixConstInt : ℤ := sumW (fun h k => 2*(h:ℤ)+2*(k:ℤ)-3)

noncomputable def finalPrefixNumerator : ℝ :=
  (prefixConstInt:ℝ)/2 +
  2*(∑ k ∈ Finset.range 256,
    ((grid1Int (k+1):ℝ)*logGrid (k+1) +
      ((k+1:ℕ):ℝ)*(∑ j ∈ Finset.range (2*(k+1)-1),
        (grid0Int (k+1) (j+1):ℝ)/((j+1:ℕ):ℝ))))

noncomputable def prefixOneGrid (h k : ℕ) : ℝ :=
   (h:ℝ)*logGrid k+rationalGrid h k

theorem prefixOneGrid_group :
    (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
      (shortWInt (h+1) (k+1):ℝ)*prefixOneGrid (h+1) (k+1)) =
    ∑ k ∈ Finset.range 256,
      ((grid1Int (k+1):ℝ)*logGrid (k+1) +
      ((k+1:ℕ):ℝ)*(∑ j ∈ Finset.range (2*(k+1)-1),
        (grid0Int (k+1) (j+1):ℝ)/((j+1:ℕ):ℝ))) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  unfold prefixOneGrid rationalGrid grid1Int grid0Int
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  have he :
    (∑ h ∈ Finset.range 256, (shortWInt (h+1) (k+1):ℝ) *
      (((h+1:ℕ):ℝ)*logGrid (k+1)+
        ∑ j ∈ Finset.range (2*(k+1)-1),
        ((k+1:ℕ):ℝ)*(((h+1)*(j+1)/(k+1):ℕ):ℝ)/((j+1:ℕ):ℝ))) =
    ∑ h ∈ Finset.range 256,
      ((shortWInt (h+1) (k+1):ℝ)*((h+1:ℕ):ℝ)*logGrid (k+1) +
       ∑ j ∈ Finset.range (2*(k+1)-1),
       ((k+1:ℕ):ℝ)*((shortWInt (h+1) (k+1):ℝ)*(((h+1)*(j+1)/(k+1):ℕ):ℝ)/((j+1:ℕ):ℝ))) := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [mul_add,Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j hj => by ring
  rw [he,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.mul_sum,←Finset.sum_div]

theorem prefix_grouped :
    groupedPrefixNumerator=finalPrefixNumerator := by
  unfold groupedPrefixNumerator finalPrefixNumerator
  have he (h k : ℕ) (hh : 0<h) (hk : 0<k) :
      (shortWInt h k:ℝ)*(∫ u in (0:ℝ)..2,profile h k (h*k) u/u^2) =
      (shortWInt h k:ℝ)*(((2*(h:ℝ)+2*(k:ℝ)-3)/2) + prefixOneGrid h k + prefixOneGrid k h) := by
    by_cases hc : Nat.Coprime h k
    · rw [prefix_coprime_grid h k hh hk hc]
      unfold prefixOneGrid
      ring
    · rw [shortWInt_zero_of_not_coprime h k hc]
      simp
  have hsum :
    (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
      (shortWInt (h+1) (k+1):ℝ)*
        (∫ u in (0:ℝ)..2,profile (h+1) (k+1) ((h+1)*(k+1)) u/u^2)) =
      ∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
        ((shortWInt (h+1) (k+1):ℝ)*((2*((h+1:ℕ):ℝ)+2*((k+1:ℕ):ℝ)-3)/2) +
          (shortWInt (h+1) (k+1):ℝ)*prefixOneGrid (h+1) (k+1) +
          (shortWInt (h+1) (k+1):ℝ)*prefixOneGrid (k+1) (h+1)) := by
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro k hk
    rw [he (h+1) (k+1) (by omega) (by omega)]
    ring
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  have hsym :
      (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
          (shortWInt (h+1) (k+1):ℝ)*prefixOneGrid (k+1) (h+1)) =
      ∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
          (shortWInt (h+1) (k+1):ℝ)*prefixOneGrid (h+1) (k+1) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro k hk
    rw [shortWInt_symm (k+1) (h+1)]
  rw [hsym,prefixOneGrid_group]
  unfold prefixConstInt sumW
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
  simp_rw [Finset.sum_div]
  have hc : (∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
      (shortWInt (h+1) (k+1):ℝ)*((2*((h+1:ℕ):ℝ)+2*((k+1:ℕ):ℝ)-3)/2)) =
      ∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
      ((shortWInt (h+1) (k+1):ℝ)*(2*((h+1:ℕ):ℝ)+2*((k+1:ℕ):ℝ)-3))/2 := by
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hc]
  simp_rw [Finset.sum_add_distrib]
  ring

theorem original_quad_final_grouped :
    ATK.OmegaGramRho.quad (approxG 256) historicalC =
      (finalPrefixNumerator+groupedTailNumerator)/(10^8*(L256:ℝ)) := by
  rw [original_quad_grouped,prefix_grouped]

#print axioms prefixOneGrid_group
#print axioms prefix_grouped
#print axioms original_quad_final_grouped
end ATK.D256Tail
