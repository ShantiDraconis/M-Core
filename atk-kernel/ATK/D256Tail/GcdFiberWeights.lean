import ATK.D256Tail.TailGlobalGrouping
open Finset
namespace ATK.D256Tail
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Pair256 := Fin 256 × Fin 256

def origH (p : Pair256) : ℕ := p.1.val+1
def origK (p : Pair256) : ℕ := p.2.val+1
def origD (p : Pair256) : ℕ := Nat.gcd (origH p) (origK p)
def redH (p : Pair256) : ℕ := origH p / origD p
def redK (p : Pair256) : ℕ := origK p / origD p

theorem origH_pos (p : Pair256) : 0<origH p := by simp [origH]
theorem origK_pos (p : Pair256) : 0<origK p := by simp [origK]
theorem origD_pos (p : Pair256) : 0<origD p := Nat.gcd_pos_of_pos_left _ (origH_pos p)
theorem redH_pos (p : Pair256) : 0<redH p := Nat.div_gcd_pos_of_pos_left _ (origH_pos p)
theorem redK_pos (p : Pair256) : 0<redK p := Nat.div_gcd_pos_of_pos_right _ (origK_pos p)
theorem redH_le (p : Pair256) : redH p≤256 := (Nat.div_le_self _ _).trans p.1.isLt
theorem redK_le (p : Pair256) : redK p≤256 := (Nat.div_le_self _ _).trans p.2.isLt
theorem red_coprime (p : Pair256) : Nat.Coprime (redH p) (redK p) :=
  Nat.gcd_div_gcd_div_gcd_of_pos_left (origH_pos p)

def redIndex (p : Pair256) : Pair256 :=
    (⟨redH p-1,by have := redH_le p; omega⟩,⟨redK p-1,by have := redK_le p; omega⟩)

theorem redIndex_H (p : Pair256) : origH (redIndex p)=redH p :=
  Nat.sub_add_cancel (redH_pos p)
theorem redIndex_K (p : Pair256) : origK (redIndex p)=redK p :=
  Nat.sub_add_cancel (redK_pos p)

theorem redIndex_coprime (p : Pair256) :
    Nat.Coprime (origH (redIndex p)) (origK (redIndex p)) := by
  rw [redIndex_H,redIndex_K]; exact red_coprime p

theorem redIndex_swap (p : Pair256) : redIndex p.swap = (redIndex p).swap := by
  unfold redIndex redH redK origD origH origK
  simp [Nat.gcd_comm p.2.val.succ p.1.val.succ]

noncomputable def origWeight (p : Pair256) : ℝ :=
    historicalC p.1 * historicalC p.2 / ((Nat.lcm (origH p) (origK p):ℕ):ℝ)

theorem origWeight_swap (p : Pair256) : origWeight p.swap = origWeight p := by
  unfold origWeight origH origK
  simp [Nat.lcm_comm, mul_comm]

noncomputable def fiberWeight (q : Pair256) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset Pair256).filter (fun p => redIndex p=q), origWeight p

theorem fiberWeight_zero (q : Pair256)
    (hc : ¬Nat.Coprime (origH q) (origK q)) : fiberWeight q=0 := by
  unfold fiberWeight
  apply Finset.sum_eq_zero
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  have H := redIndex_coprime p
  rw [h] at H
  exact (hc H).elim

theorem fiberWeight_swap (q : Pair256) : fiberWeight q.swap=fiberWeight q := by
  classical
  unfold fiberWeight
  apply Finset.sum_bij (fun p _ => p.swap)
  · intro p hp
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
    rw [redIndex_swap]
    simp [hp]
  · intro a ha b hb e
    simpa using congrArg Prod.swap e
  · intro b hb
    refine ⟨b.swap,?_,by simp⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hb ⊢
    rw [redIndex_swap,hb]
  · intro p hp
    exact (origWeight_swap p).symm

theorem fiber_group (T : ℕ → ℕ → ℝ) :
    (∑ p : Pair256, origWeight p*T (redH p) (redK p)) =
      ∑ q : Pair256, fiberWeight q*T (origH q) (origK q) := by
  rw [←Finset.sum_fiberwise (Finset.univ : Finset Pair256) redIndex
    (fun p => origWeight p*T (redH p) (redK p))]
  apply Finset.sum_congr rfl
  intro q hq
  unfold fiberWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  rw [←h,redIndex_H,redIndex_K]

noncomputable def W (h k : ℕ) : ℝ :=
  if hh : 0<h ∧ h≤256 then
    if hk : 0<k ∧ k≤256 then fiberWeight (⟨h-1,by omega⟩,⟨k-1,by omega⟩) else 0
  else 0

theorem W_at (q : Pair256) : W (origH q) (origK q) = fiberWeight q := by
  unfold W origH origK
  rw [dif_pos ⟨by omega,q.1.isLt⟩,dif_pos ⟨by omega,q.2.isLt⟩]
  congr <;> simp

theorem W_symm (h k : ℕ) : W h k=W k h := by
  unfold W
  by_cases hh : 0<h ∧ h≤256
  · by_cases hk : 0<k ∧ k≤256
    · rw [dif_pos hh,dif_pos hk,dif_pos hk,dif_pos hh]
      exact (fiberWeight_swap (⟨h-1,by omega⟩,⟨k-1,by omega⟩)).symm
    · simp [hh,hk]
  · simp [hh]

theorem W_zero_of_not_coprime (h k : ℕ) (hc : ¬Nat.Coprime h k) : W h k=0 := by
  unfold W
  split
  next hh =>
    split
    next hk =>
      apply fiberWeight_zero
      unfold origH origK
      simp only
      rwa [Nat.sub_add_cancel hh.1,Nat.sub_add_cancel hk.1]
    next => rfl
  next => rfl

theorem fiber_group_range (T : ℕ → ℕ → ℝ) :
    (∑ p : Pair256, origWeight p*T (redH p) (redK p)) =
      ∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
        W (h+1) (k+1)*T (h+1) (k+1) := by
  rw [fiber_group,Fintype.sum_prod_type]
  simp_rw [←W_at]
  unfold origH origK
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro h hh
  rw [←Fin.sum_univ_eq_sum_range]

theorem orig_lcm_eq (p : Pair256) :
    Nat.lcm (origH p) (origK p)=origD p*(redH p*redK p) := by
  have h := Nat.gcd_mul_lcm (origH p) (origK p)
  have h1 : origD p*redH p=origH p := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h2 : origD p*redK p=origK p := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  apply Nat.eq_of_mul_eq_mul_left (origD_pos p)
  change origD p * Nat.lcm (origH p) (origK p) = _
  rw [show origD p*Nat.lcm (origH p) (origK p)=origH p*origK p from h,←h1,←h2]
  ring

noncomputable def gramNumerator (h k : ℕ) : ℝ :=
  (∫ u in (0:ℝ)..2, profile h k (h*k) u/u^2)+separatedTail h k (h*k) 60

theorem original_quad_fiber :
    ATK.OmegaGramRho.quad (approxG 256) historicalC =
      ∑ h ∈ Finset.range 256, ∑ k ∈ Finset.range 256,
          W (h+1) (k+1)*gramNumerator (h+1) (k+1) := by
  rw [←fiber_group_range gramNumerator,Fintype.sum_prod_type]
  unfold ATK.OmegaGramRho.quad
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  let p : Pair256 := (i,j)
  have hr := gramApprox_gcd_reduction (origH p) (origK p) (origH_pos p) (origK_pos p)
  dsimp only at hr
  change historicalC i * gramApprox (origH p) (origK p) (Nat.lcm (origH p) (origK p))*historicalC j =
      origWeight p*gramNumerator (redH p) (redK p)
  rw [hr,origWeight,orig_lcm_eq]
  unfold gramApprox gramNumerator redH redK origD
  push_cast
  ring

#print axioms W_symm
#print axioms W_zero_of_not_coprime
#print axioms original_quad_fiber
end ATK.D256Tail
