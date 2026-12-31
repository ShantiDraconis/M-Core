import ATK.D256Tail.MomentTaylor
open Finset Set
namespace ATK.D256Tail
set_option maxHeartbeats 0

theorem jumpC_nonneg_increment (h k n : ℕ) :
    0 ≤ jumpC h k (n+1)-jumpC h k n := by
  rw [jumpC_increment]
  split <;> split <;> positivity

theorem jumpD_nonneg_increment (h k n : ℕ) :
    0 ≤ jumpD h k (n+1)-jumpD h k n := by
  rw [jumpD_increment]
  split <;> split <;> positivity

theorem jumpC_bound (h k n : ℕ) (hh : 0<h) (hk : 0<k) (hn : n≤h*k) :
    jumpC h k n ≤ 2*(h:ℝ)*k := by
  have hq : n/h≤k := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hn)
  have hr : n/k≤h := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hn)
  have hq' : ((n/h:ℕ):ℝ)≤k := by exact_mod_cast hq
  have hr' : ((n/k:ℕ):ℝ)≤h := by exact_mod_cast hr
  unfold jumpC
  nlinarith [mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α:=ℝ) h),
    mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α:=ℝ) k)]

theorem jumpD_bound (h k n : ℕ) (hh : 0<h) (hk : 0<k) (hn : n≤h*k) :
    jumpD h k n ≤ (h:ℝ)*k := by
  have hq : n/h≤k := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hn)
  have hr : n/k≤h := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hn)
  unfold jumpD
  have h := mul_le_mul (show ((n/h:ℕ):ℝ)≤k by exact_mod_cast hq)
      (show ((n/k:ℕ):ℝ)≤h by exact_mod_cast hr) (by positivity) (by positivity : 0≤(k:ℝ))
  simpa [mul_comm] using h

noncomputable def tailFormula (h k : ℕ) (F : ℕ → ℝ → ℝ) : ℝ :=
  let P := h*k
  ((h:ℝ)*k*F 2 1 - jumpC h k (P-1)*F 1 1 + jumpD h k (P-1)*F 0 1 +
    ∑ i ∈ Finset.range (P-1),
      ((jumpC h k (i+1)-jumpC h k i)*F 1 (((i+1:ℕ):ℝ)/(h*k)) -
       (jumpD h k (i+1)-jumpD h k i)*F 0 (((i+1:ℕ):ℝ)/(h*k)))) / ((h:ℝ)*k)

theorem tailFormula_actual (h k : ℕ) (hh : 0<h) (hk : 0<k) :
    tailFormula h k (fun e u => momentPrimitive e 60 u) =
      separatedTail h k (h*k) 60 / ((h:ℝ)*k) := by
  unfold tailFormula
  dsimp only
  rw [contracted_telescoped h k 60 hh hk,
    jump_sum_filter h k (h*k-1)
      (fun i => momentPrimitive 1 60 ((i:ℝ)/(h*k)))
      (fun i => momentPrimitive 0 60 ((i:ℝ)/(h*k)))]

theorem tailFormula_error (h k : ℕ) (hh : 0<h) (hk : 0<k)
    (F : ℕ → ℝ → ℝ) (eps : ℝ) (heps : 0≤eps)
    (hF : ∀ e≤2, ∀ u ∈ Set.Icc (0:ℝ) 1, |F e u - momentPrimitive e 60 u| ≤ eps) :
    |tailFormula h k F - separatedTail h k (h*k) 60/((h:ℝ)*k)| ≤ 7*eps := by
  rw [←tailFormula_actual h k hh hk]
  let P := h*k
  let n := P-1
  let E := fun e u => F e u - momentPrimitive e 60 u
  have hp : 0 < (h:ℝ)*k := by positivity
  have hn : n ≤ h*k := by dsimp [n,P]; omega
  have hc := jumpC_bound h k n hh hk hn
  have hd := jumpD_bound h k n hh hk hn
  have hc0 : 0≤jumpC h k n := by unfold jumpC; positivity
  have hd0 : 0≤jumpD h k n := by unfold jumpD; positivity
  have hu (i : ℕ) (hi : i ∈ Finset.range n) :
      ((i+1:ℕ):ℝ)/(h*k) ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_one hp).2
      exact_mod_cast ((Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans hn)
  have hsum :
    |∑ i ∈ Finset.range n,
      ((jumpC h k (i+1)-jumpC h k i)*E 1 (((i+1:ℕ):ℝ)/(h*k)) -
       (jumpD h k (i+1)-jumpD h k i)*E 0 (((i+1:ℕ):ℝ)/(h*k)))| ≤
    (jumpC h k n+jumpD h k n)*eps := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range n, ((jumpC h k (i+1)-jumpC h k i) + (jumpD h k (i+1)-jumpD h k i))*eps := by
        apply Finset.sum_le_sum
        intro i hi
        have a := jumpC_nonneg_increment h k i
        have b := jumpD_nonneg_increment h k i
        refine (abs_sub _ _).trans ?_
        rw [abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg b,add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hF 1 (by decide) _ (hu i hi)) a)
          (mul_le_mul_of_nonneg_left (hF 0 (by decide) _ (hu i hi)) b)
      _ = _ := by
        rw [←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_range_sub,Finset.sum_range_sub]
        simp [jumpC,jumpD]
  have hchange : tailFormula h k F-tailFormula h k (fun e u => momentPrimitive e 60 u) = tailFormula h k E := by
    unfold tailFormula E
    dsimp only
    rw [←sub_div]
    have he : (∑ i ∈ Finset.range n, ((jumpC h k (i+1)-jumpC h k i)*(F 1 (((i+1:ℕ):ℝ)/(h*k))-
          momentPrimitive 1 60 (((i+1:ℕ):ℝ)/(h*k))) -
        (jumpD h k (i+1)-jumpD h k i)*(F 0 (((i+1:ℕ):ℝ)/(h*k))-
          momentPrimitive 0 60 (((i+1:ℕ):ℝ)/(h*k))))) =
      (∑ i ∈ Finset.range n, ((jumpC h k (i+1)-jumpC h k i)*F 1 (((i+1:ℕ):ℝ)/(h*k))-
          (jumpD h k (i+1)-jumpD h k i)*F 0 (((i+1:ℕ):ℝ)/(h*k)))) -
      ∑ i ∈ Finset.range n, ((jumpC h k (i+1)-jumpC h k i)*momentPrimitive 1 60 (((i+1:ℕ):ℝ)/(h*k))-
          (jumpD h k (i+1)-jumpD h k i)*momentPrimitive 0 60 (((i+1:ℕ):ℝ)/(h*k))) := by
        rw [←Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i hi => by ring
    change _ = (_ - _ + _ + (∑ i ∈ Finset.range n, _))/_
    rw [he]
    ring
  rw [hchange]
  unfold tailFormula
  dsimp only
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h2 := hF 2 (by decide) 1 (by norm_num : (1:ℝ) ∈ Set.Icc 0 1)
  have h1 := hF 1 (by decide) 1 (by norm_num : (1:ℝ) ∈ Set.Icc 0 1)
  have h0 := hF 0 (by decide) 1 (by norm_num : (1:ℝ) ∈ Set.Icc 0 1)
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) hsum).trans ?_
  refine (add_le_add (add_le_add (abs_sub _ _) (le_refl _)) (le_refl _)).trans ?_
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),abs_of_nonneg hc0,abs_of_nonneg hd0]
  change (h:ℝ)*k * |E 2 1| + |jumpC h k n| * |E 1 1| + |jumpD h k n| * |E 0 1| +
      (jumpC h k n+jumpD h k n)*eps ≤ _
  rw [abs_of_nonneg hc0,abs_of_nonneg hd0]
  apply le_trans (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h2 hp.le) (mul_le_mul_of_nonneg_left h1 hc0))
      (mul_le_mul_of_nonneg_left h0 hd0)) (le_refl _))
  nlinarith [mul_le_mul_of_nonneg_right hc heps,mul_le_mul_of_nonneg_right hd heps]

theorem taylor_weighted_budget :
    (7*(4:ℝ)/10^16)*(62524/1000)^2 < (11:ℝ)/10^12 := by norm_num

#print axioms tailFormula_error
#print axioms taylor_weighted_budget
end ATK.D256Tail
