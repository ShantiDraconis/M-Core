import ATK.D256Tail.TableConcrete

open Finset
namespace ATK.D256Tail

theorem sum_divisible_grid (d n : ℕ) (hd : 0<d) (F : ℕ → ℝ) :
    (∑ i ∈ (Finset.range n).filter (fun i => d∣i+1), F i) =
    ∑ j ∈ Finset.range (n/d), F (d*(j+1)-1) := by
  classical
  symm
  apply Finset.sum_bij (fun j _ => d*(j+1)-1)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have hp : 0<d*(j+1) := by positivity
    have hle : d*(j+1)≤n := by
      have h := (Nat.le_div_iff_mul_le hd).mp (Nat.succ_le_of_lt hj')
      simpa [Nat.mul_comm] using h
    simp only [Finset.mem_filter,Finset.mem_range,Nat.sub_add_cancel hp]
    exact ⟨by omega, dvd_mul_right _ _⟩
  · intro a ha b hb e
    have hap : 0<d*(a+1) := by positivity
    have hbp : 0<d*(b+1) := by positivity
    have he : d*(a+1)=d*(b+1) := by omega
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hd he)
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    obtain ⟨q,hq⟩ := hi'.2
    have hq0 : 0<q := by
      by_contra! h
      simp [show q=0 by omega] at hq
    refine ⟨q-1,Finset.mem_range.mpr ?_,?_⟩
    · have he : q≤n/d := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm,←hq]; exact Finset.mem_range.mp hi'.1)
      omega
    · rw [Nat.sub_add_cancel hq0,←hq]
      omega
  · intro j hj
    rfl

theorem sum_sparse_grid (h k n : ℕ) (hh : 0<h) (hk : 0<k) (F : ℕ → ℝ) :
    (∑ i ∈ (Finset.range n).filter (fun i => h∣i+1 ∨ k∣i+1), F i) =
    (∑ j ∈ Finset.range (n/h), F (h*(j+1)-1)) +
    (∑ j ∈ Finset.range (n/k), if h∣k*(j+1) then 0 else F (k*(j+1)-1)) := by
  classical
  have hset : ((Finset.range n).filter (fun i => h∣i+1 ∨ k∣i+1)) =
      ((Finset.range n).filter (fun i => h∣i+1)) ∪
      ((Finset.range n).filter (fun i => k∣i+1 ∧ ¬h∣i+1)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_union]
    tauto
  have hdisj : Disjoint ((Finset.range n).filter (fun i => h∣i+1))
      ((Finset.range n).filter (fun i => k∣i+1 ∧ ¬h∣i+1)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact (Finset.mem_filter.mp hi').2.2 (Finset.mem_filter.mp hi).2
  rw [hset,Finset.sum_union hdisj,sum_divisible_grid h n hh]
  congr 1
  have hf : (∑ i ∈ (Finset.range n).filter (fun i => k∣i+1 ∧ ¬h∣i+1), F i) =
    ∑ i ∈ (Finset.range n).filter (fun i => k∣i+1), if h∣i+1 then 0 else F i := by
    calc
      _ = ∑ i ∈ (Finset.range n).filter (fun i => k∣i+1), if ¬h∣i+1 then F i else 0 := by
        rw [←Finset.sum_filter]
        apply Finset.sum_congr
        · ext i
          simp only [Finset.mem_filter]
          tauto
        · intro i hi
          rfl
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases H : h∣i+1 <;> simp [H]
  rw [hf,sum_divisible_grid k n hk]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : 0<k*(i+1) := by positivity
  rw [Nat.sub_add_cancel hp]

#print axioms sum_divisible_grid
#print axioms sum_sparse_grid
end ATK.D256Tail
