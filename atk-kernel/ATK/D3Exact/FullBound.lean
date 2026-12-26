import ATK.D3Exact.Periodic
import Mathlib.Analysis.PSeries
open MeasureTheory Set Filter Topology
open scoped BigOperators
namespace ExactD3
open ATK.Conditional.Riemann
noncomputable def f (t : ℝ) : ℝ := realResidual t ^ 2 / t^2

theorem integrableF : IntegrableOn f (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_rpow_iff'
    (fun t => ATK.BaezDuarteBridge.res coeff t ^ 2) (show (-1 : ℝ) ≠ 0 by norm_num)).2
    (ATK.BaezDuarteBridge.integrable_res_sq coeff)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t ht
  norm_num [f, realResidual, ATK.BaezDuarteBridge.res, smul_eq_mul,
    Real.rpow_neg_one, Real.rpow_neg_natCast]
  ring

theorem intF {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) :
    IntervalIntegrable f volume l r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr (integrableF.mono_set
    (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hl)))

theorem subcell_upper (n j p : ℕ) (hn : 1 ≤ n) (hp : 0 < p) (hj : j < p) :
    (∫ t in ((n : ℝ) + (j : ℝ)/p)..((n : ℝ)+(j+1:ℕ)/p), f t) ≤ (chord n j p : ℝ) := by
  let h : ℝ := 1/(p:ℝ)
  let l : ℝ := n+j*h
  let r := l+h
  let a : ℝ := (intercept n : ℝ)+(slope : ℝ)*j*h
  let d : ℝ := (slope : ℝ)*h
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hh : 0 < h := by dsimp [h]; positivity
  have hl : 0 < l := by
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    dsimp [l]
    positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hend1 : (n:ℝ) + (j:ℝ)/p = l := by simp [l,h,div_eq_mul_inv]
  have hend2 : (n:ℝ) + (↑(j+1:ℕ):ℝ)/p = r := by
    simp only [r,l,h, Nat.cast_add,Nat.cast_one]
    ring
  rw [hend1,hend2]
  have hsub : (∫ t in l..r, f t) = h * (∫ u in (0:ℝ)..1, f (h*u+l)) := by
    have e := intervalIntegral.smul_integral_comp_mul_add (f := f) (a := (0:ℝ)) (b := 1) h l
    simpa [smul_eq_mul,r,add_comm l h] using e.symm
  rw [hsub]
  have hfun : (∫ u in (0:ℝ)..1, f (h*u+l)) =
      ∫ u in (0:ℝ)..1, (a+d*u)^2/((1-u)*l+u*r)^2 := by
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    rw [uIoo_of_le zero_le_one] at hu
    have hau : 0 ≤ (j:ℝ)*h+h*u := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.le) (mul_nonneg hh.le hu.1.le)
    have hjp : (j:ℝ)+1 ≤ p := by exact_mod_cast (Nat.succ_le_of_lt hj)
    have hub : (j:ℝ)*h+h*u < 1 := by
      dsimp [h] at *
      have h1 : (j:ℝ) + u < p := by linarith [hu.2]
      have h2 : ((j:ℝ)+u)/p < 1 := (div_lt_one hp').2 h1
      convert h2 using 1 <;> ring
    have et : h*u+l = (n:ℝ)+((j:ℝ)*h+h*u) := by dsimp [l]; ring
    have ed : h*u+l = (1-u)*l+u*r := by dsimp [r]; ring
    dsimp only [f]
    rw [et,realResidual_cell n hn hau hub,← et,ed]
    congr 2
    dsimp [a,d]
    ring
  rw [hfun]
  have hbound := normalized_cell_upper l r a d hl hr
  have heq : (chord n j p : ℝ) = h * ((a^2/2+a*d/3+d^2/12)/l^2+
      (a^2/2+2*a*d/3+d^2/4)/r^2) := by
    push_cast [chord]
    rfl
  rw [heq]
  exact mul_le_mul_of_nonneg_left hbound hh.le

#print axioms integrableF
#print axioms subcell_upper
end ExactD3

namespace ExactD3
open ATK.Conditional.Riemann
open Finset intervalIntegral

theorem list_sum_range_eq_finset {A : Type*} [AddCommMonoid A] (g : ℕ → A) (n : ℕ) :
    ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem real_round (q : ℚ) : (q : ℝ) ≤ (units q : ℝ) / (scale : ℝ) := by
  exact_mod_cast rounding_valid q

theorem cell_upper (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (n:ℝ)..(n+1:ℕ), f t) ≤ (cellUnits n : ℝ)/(scale : ℝ) := by
  let p := subdivisions n
  have hp : 0 < p := by dsimp [p,subdivisions]; split <;> decide
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  let z : ℕ → ℝ := fun j => n+(j:ℝ)/p
  have hz0 : z 0 = n := by simp [z]
  have hzp : z p = (n+1:ℕ) := by simp [z,hp'.ne']
  have hpart := sum_integral_adjacent_intervals (f:=f) (a:=z) (n:=p)
    (fun k hk => intF (by dsimp [z]; positivity) (by dsimp [z]; push_cast; gcongr <;> linarith))
  rw [hz0,hzp] at hpart
  rw [← hpart]
  calc
    _ ≤ ∑ j ∈ Finset.range p, (chord n j p : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact subcell_upper n j p hn hp (Finset.mem_range.mp hj)
    _ ≤ ∑ j ∈ Finset.range p, (units (chord n j p) : ℝ)/(scale : ℝ) :=
      Finset.sum_le_sum (fun j hj => real_round _)
    _ = _ := by
      rw [← Finset.sum_div]
      unfold cellUnits
      rw [list_sum_range_eq_finset]
      push_cast
      rfl

theorem near_integral : (∫ t in (0:ℝ)..1, f t) = (slope : ℝ)^2 := by
  have he : (∫ t in (0:ℝ)..1, f t) = ∫ _t in (0:ℝ)..1, (slope : ℝ)^2 := by
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    rw [uIoo_of_le zero_le_one] at hx
    exact near_integrand_constant hx.1 hx.2
  rw [he]
  simp

set_option maxHeartbeats 1000000 in
theorem prefix_upper_generic (N : ℕ) :
    (∫ t in (0:ℝ)..((N:ℝ)+1), f t) ≤
      ((units (slope^2) + ((List.range N).map (fun i => cellUnits (i+1))).sum : ℤ) : ℝ)/(scale : ℝ) := by
  have hpart := sum_integral_adjacent_intervals (f:=f) (a:=fun j : ℕ => (j:ℝ)+1) (n:=N)
    (fun k hk => intF (by positivity) (by push_cast; linarith))
  simp only [Nat.cast_zero,zero_add] at hpart
  have h01 : IntervalIntegrable f volume 0 1 := intF (by norm_num) (by norm_num)
  have h1N : IntervalIntegrable f volume 1 ((N:ℝ)+1) :=
    intF (by norm_num) (by have h : (0:ℝ) ≤ N := Nat.cast_nonneg _; linarith)
  rw [← integral_add_adjacent_intervals h01 h1N, near_integral, ← hpart]
  calc
    _ ≤ (units (slope^2) : ℝ)/(scale : ℝ) + ∑ j ∈ Finset.range N,
        (cellUnits (j+1) : ℝ)/(scale : ℝ) := by
      apply add_le_add
      · have h := real_round (slope^2)
        push_cast at h
        exact h
      · exact Finset.sum_le_sum fun j hj => by
          have h := cell_upper (j+1) (by omega)
          simp only [Nat.cast_add,Nat.cast_one] at h ⊢
          exact h
    _ = _ := by
      rw [← Finset.sum_div, ← add_div]
      rw [list_sum_range_eq_finset]
      push_cast
      rfl

theorem prefix_upper :
    (∫ t in (0:ℝ)..600, f t) ≤ (prefixUnits : ℝ)/(scale : ℝ) := by
  have h := prefix_upper_generic 599
  change (∫ t in (0:ℝ)..((599:ℝ)+1), f t) ≤ (prefixUnits : ℝ)/(scale : ℝ) at h
  rw [show (599:ℝ)+1=600 by norm_num] at h
  exact h

#print axioms real_round
#print axioms cell_upper
#print axioms prefix_upper
end ExactD3
