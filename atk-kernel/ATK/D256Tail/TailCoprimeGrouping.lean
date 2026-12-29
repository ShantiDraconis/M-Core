import ATK.D256Tail.SymmetricPairReplay
open Finset Set
namespace ATK.D256Tail

theorem coprime_no_inner_overlap (h k t : ℕ) (hc : Nat.Coprime h k)
    (ht : 0<t) (htP : t<h*k) (hdh : h∣t) : ¬k∣t := by
  intro hdk
  have hp : h*k∣t := by
    have hL : Nat.lcm h k = h*k := (Nat.lcm_eq_mul_iff).2 (Or.inr (Or.inr hc))
    rw [←hL,Nat.lcm_dvd_iff]; exact ⟨hdh,hdk⟩
  exact (not_le_of_gt htP) (Nat.le_of_dvd ht hp)

theorem jump_h_multiple (h k t : ℕ) (ht : 0<t) (hdh : h∣t) (hdk : ¬k∣t) :
    jumpC h k (t-1+1)-jumpC h k (t-1) = h ∧
    jumpD h k (t-1+1)-jumpD h k (t-1) = ((t/k:ℕ):ℝ) := by
  have he : t-1+1=t := Nat.sub_add_cancel ht
  have hh : h∣t-1+1 := by rwa [he]
  have hk : ¬k∣t-1+1 := by rwa [he]
  rw [jumpC_increment,jumpD_increment]
  simp [hh,hk]
  have e := Nat.succ_div_of_not_dvd hk
  rw [he] at e
  exact_mod_cast e.symm

theorem jump_k_multiple (h k t : ℕ) (ht : 0<t) (hdk : k∣t) (hdh : ¬h∣t) :
    jumpC h k (t-1+1)-jumpC h k (t-1) = k ∧
    jumpD h k (t-1+1)-jumpD h k (t-1) = ((t/h:ℕ):ℝ) := by
  have he : t-1+1=t := Nat.sub_add_cancel ht
  have hh : ¬h∣t-1+1 := by rwa [he]
  have hk : k∣t-1+1 := by rwa [he]
  rw [jumpC_increment,jumpD_increment]
  simp [hh,hk]
  have e := Nat.succ_div_of_not_dvd hh
  rw [he] at e
  exact_mod_cast e.symm

theorem range_div_prod_pred (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    (h*k-1)/h=k-1 := by
  have hp : 0<h*k := Nat.mul_pos hh hk
  have hdiv : h∣(h*k-1)+1 := by rw [Nat.sub_add_cancel hp]; exact dvd_mul_right _ _
  have e := Nat.succ_div_of_dvd hdiv
  rw [Nat.sub_add_cancel hp,Nat.mul_div_cancel_left _ hh] at e
  omega

/-- Split the internal common-period jump sum into two nonintersecting
one-dimensional grids, using coprimality after gcd reduction.  The
coefficient of the first primitive is independent of the numerator;
the coefficient of the zeroth primitive is a single floor. -/
theorem coprime_tail_jump_sum (h k : ℕ) (hh : 0<h) (hk : 0<k)
    (hc : Nat.Coprime h k) (F G : ℝ → ℝ) :
    (∑ i ∈ (Finset.range (h*k-1)).filter (fun i => h∣i+1 ∨ k∣i+1),
      ((jumpC h k (i+1)-jumpC h k i)*F (((i+1:ℕ):ℝ)/(h*k)) -
       (jumpD h k (i+1)-jumpD h k i)*G (((i+1:ℕ):ℝ)/(h*k)))) =
    (∑ j ∈ Finset.range (k-1), ((h:ℝ)*F (((j+1:ℕ):ℝ)/k) -
       (((h*(j+1)/k:ℕ):ℝ))*G (((j+1:ℕ):ℝ)/k))) +
    (∑ j ∈ Finset.range (h-1), ((k:ℝ)*F (((j+1:ℕ):ℝ)/h) -
       (((k*(j+1)/h:ℕ):ℝ))*G (((j+1:ℕ):ℝ)/h))) := by
  rw [sum_sparse_grid h k (h*k-1) hh hk,
    range_div_prod_pred h k hh hk,Nat.mul_comm h k,range_div_prod_pred k h hk hh]
  -- restore product order in real normalizations
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    let t := h*(j+1)
    have ht : 0<t := by positivity
    have htP : t<h*k := Nat.mul_lt_mul_of_pos_left (by have := Finset.mem_range.mp hj; omega) hh
    have hdh : h∣t := dvd_mul_right _ _
    have hdk := coprime_no_inner_overlap h k t hc ht htP hdh
    have e := jump_h_multiple h k t ht hdh hdk
    have eu : (((t-1+1:ℕ):ℝ)/(h*k)) = (((j+1:ℕ):ℝ)/k) := by
      rw [Nat.sub_add_cancel ht]
      dsimp [t]
      push_cast
      field_simp
    change _ = (h:ℝ)*F _-((t/k:ℕ):ℝ)*G _
    rw [e.1,e.2,eu]
  · apply Finset.sum_congr rfl
    intro j hj
    let t := k*(j+1)
    have ht : 0<t := by positivity
    have htP : t<h*k := by
      rw [Nat.mul_comm h k]
      exact Nat.mul_lt_mul_of_pos_left (by have := Finset.mem_range.mp hj; omega) hk
    have hdk : k∣t := dvd_mul_right _ _
    have hdh : ¬h∣t := coprime_no_inner_overlap k h t hc.symm ht (by rwa [Nat.mul_comm]) hdk
    have e := jump_k_multiple h k t ht hdk hdh
    have eu : (((t-1+1:ℕ):ℝ)/(h*k)) = (((j+1:ℕ):ℝ)/h) := by
      rw [Nat.sub_add_cancel ht]
      dsimp [t]
      push_cast
      field_simp
    change (if h∣t then 0 else _) = (k:ℝ)*F _-((t/h:ℕ):ℝ)*G _
    rw [if_neg hdh,e.1,e.2,eu]

#print axioms coprime_tail_jump_sum
end ATK.D256Tail
