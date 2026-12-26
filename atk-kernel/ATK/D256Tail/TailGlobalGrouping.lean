import ATK.D256Tail.TailCoprimeGrouping
open Finset
namespace ATK.D256Tail

noncomputable def oneGrid (h k : ℕ) (F G : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k-1), ((h:ℝ)*F (((j+1:ℕ):ℝ)/k) -
       (((h*(j+1)/k:ℕ):ℝ))*G (((j+1:ℕ):ℝ)/k))

/-- Exact weighted aggregation: evaluate each primitive on each grid only
once, after first collecting the integer floor coefficients across h.
No numerical or positivity assumption on W. -/
theorem oneGrid_group (N : ℕ) (W : ℕ → ℕ → ℝ) (F G : ℝ → ℝ) :
    (∑ h ∈ Finset.range N, ∑ k ∈ Finset.range N,
       W (h+1) (k+1)*oneGrid (h+1) (k+1) F G) =
    ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range k,
      ((∑ h ∈ Finset.range N,W (h+1) (k+1)*((h+1:ℕ):ℝ)) * F (((j+1:ℕ):ℝ)/((k+1:ℕ):ℝ)) -
       (∑ h ∈ Finset.range N,W (h+1) (k+1)*((((h+1)*(j+1)/(k+1):ℕ):ℝ))) * G (((j+1:ℕ):ℝ)/((k+1:ℕ):ℝ))) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  unfold oneGrid
  simp only [Nat.add_sub_cancel]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun h hh => by ring

theorem twoGrid_group_symmetric (N : ℕ) (W : ℕ → ℕ → ℝ) (F G : ℝ → ℝ)
    (hW : ∀ h k, W h k=W k h) :
    (∑ h ∈ Finset.range N, ∑ k ∈ Finset.range N,
       W (h+1) (k+1)*(oneGrid (h+1) (k+1) F G + oneGrid (k+1) (h+1) F G)) =
    2*(∑ k ∈ Finset.range N, ∑ j ∈ Finset.range k,
      ((∑ h ∈ Finset.range N,W (h+1) (k+1)*((h+1:ℕ):ℝ)) * F (((j+1:ℕ):ℝ)/((k+1:ℕ):ℝ)) -
       (∑ h ∈ Finset.range N,W (h+1) (k+1)*((((h+1)*(j+1)/(k+1):ℕ):ℝ))) * G (((j+1:ℕ):ℝ)/((k+1:ℕ):ℝ)))) := by
  simp_rw [mul_add,Finset.sum_add_distrib]
  have e : (∑ h ∈ Finset.range N, ∑ k ∈ Finset.range N,
      W (h+1) (k+1)*oneGrid (k+1) (h+1) F G) =
      ∑ h ∈ Finset.range N, ∑ k ∈ Finset.range N,
      W (h+1) (k+1)*oneGrid (h+1) (k+1) F G := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro h hh
    rw [hW (h+1) (k+1)]
  rw [e,oneGrid_group]
  ring

/-- Connect the grouped formula to the actual common-period separatedTail. -/
theorem separatedTail_coprime_grid (h k : ℕ) (hh : 0<h) (hk : 0<k)
    (hc : Nat.Coprime h k) :
    separatedTail h k (h*k) 60 =
      ((h:ℝ)*k)*momentPrimitive 2 60 1 -
      jumpC h k (h*k-1)*momentPrimitive 1 60 1 +
      jumpD h k (h*k-1)*momentPrimitive 0 60 1 +
      oneGrid h k (momentPrimitive 1 60) (momentPrimitive 0 60) +
      oneGrid k h (momentPrimitive 1 60) (momentPrimitive 0 60) := by
  rw [contracted_telescoped h k 60 hh hk,
      coprime_tail_jump_sum h k hh hk hc]
  unfold oneGrid
  ring

#print axioms oneGrid_group
#print axioms twoGrid_group_symmetric
#print axioms separatedTail_coprime_grid
end ATK.D256Tail
