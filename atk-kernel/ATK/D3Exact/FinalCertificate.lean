import ATK.D3Exact.TailBound
open MeasureTheory Set Filter Topology Finset intervalIntegral
open scoped BigOperators
namespace ExactD3
open ATK.Conditional.Riemann
theorem periodSquare_nonneg : 0 ≤ (periodSquare : ℝ) := by
  rw [periodSquare_exact]
  norm_num

theorem inv_sq_telescopic (x : ℝ) (hx : 1 < x) :
    1/x^2 ≤ 1/(x-1)-1/x := by
  have hxp : 0 < x := by linarith
  have hp : 0 < x-1 := by linarith
  have he : 1/(x-1)-1/x = 1/((x-1)*x) := by
    field_simp
    ring
  rw [he]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith

theorem period_tail_telescopic (N : ℕ) :
    (∫ t in (6*((N:ℝ)+100))..(6*((N:ℝ)+101)), f t) ≤
      ((periodSquare:ℝ)/36)*(1/((N:ℝ)+99)-1/((N:ℝ)+100)) := by
  have h := period_tail_bound (N+100) (by omega)
  push_cast at h
  have hp : 1 < (N:ℝ)+100 := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have htel := inv_sq_telescopic ((N:ℝ)+100) hp
  have he1 : (6*((N:ℝ)+100+1)) = 6*((N:ℝ)+101) := by ring
  rw [he1] at h
  calc
    _ ≤ (periodSquare:ℝ)/(6*((N:ℝ)+100))^2 := h
    _ = ((periodSquare:ℝ)/36)*(1/((N:ℝ)+100)^2) := by
      have hne : (N:ℝ)+100 ≠ 0 := by linarith
      field_simp
      <;> ring
    _ ≤ ((periodSquare:ℝ)/36)*(1/(((N:ℝ)+100)-1)-1/((N:ℝ)+100)) :=
      mul_le_mul_of_nonneg_left htel (div_nonneg periodSquare_nonneg (by norm_num))
    _ = _ := by ring

theorem finite_tail_bound (N : ℕ) :
    (∫ t in (600:ℝ)..(6*((N:ℝ)+100)), f t) ≤
      ((periodSquare:ℝ)/36)*(1/99-1/((N:ℝ)+99)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
    have h01 : IntervalIntegrable f volume 600 (6*((N:ℝ)+100)) :=
      intF (by norm_num) (by linarith)
    have h12 : IntervalIntegrable f volume (6*((N:ℝ)+100)) (6*((N:ℝ)+101)) :=
      intF (by linarith) (by linarith)
    simp only [Nat.cast_succ]
    have he : 6*((N:ℝ)+1+100) = 6*((N:ℝ)+101) := by ring
    rw [he, ← integral_add_adjacent_intervals h01 h12]
    calc
      _ ≤ ((periodSquare:ℝ)/36)*(1/99-1/((N:ℝ)+99)) +
        ((periodSquare:ℝ)/36)*(1/((N:ℝ)+99)-1/((N:ℝ)+100)) :=
          add_le_add ih (period_tail_telescopic N)
      _ = _ := by ring

theorem tail_bound :
    (∫ t in Ioi (600:ℝ), f t) ≤ (periodSquare:ℝ)/(36*99) := by
  have hB : Tendsto (fun N : ℕ => 6*((N:ℝ)+100)) atTop atTop := by
    exact (tendsto_atTop_add_const_right atTop (100:ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0:ℝ)<6)
  have hf : IntegrableOn f (Ioi (600:ℝ)) :=
    integrableF.mono_set (Ioi_subset_Ioi (by norm_num))
  have hlim := intervalIntegral_tendsto_integral_Ioi (a:=600) hf hB
  refine le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  refine (finite_tail_bound N).trans ?_
  have hh : 0 ≤ (1:ℝ)/((N:ℝ)+99) := by positivity
  have hC : 0 ≤ (periodSquare:ℝ)/36 := div_nonneg periodSquare_nonneg (by norm_num)
  calc
    _ ≤ ((periodSquare:ℝ)/36)*(1/99) := mul_le_mul_of_nonneg_left (sub_le_self _ hh) hC
    _ = _ := by ring

theorem D3_actual_bound : DN 3 ≤ (939:ℝ)/10000 := by
  apply (ATK.RiemannConcrete.DN_le_residualSq 3 coeff).trans
  rw [transformed_residual]
  change (∫ t in Ioi (0:ℝ), f t) ≤ _
  have hi : IntegrableOn f (Ioi (600:ℝ)) :=
    integrableF.mono_set (Ioi_subset_Ioi (by norm_num))
  have hsplit : (∫ t in Ioi (0:ℝ), f t) =
      (∫ t in (0:ℝ)..600, f t) + ∫ t in Ioi (600:ℝ), f t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤600)]
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrableF.mono_set Ioc_subset_Ioi_self) hi, Ioc_union_Ioi_eq_Ioi (by norm_num)]
  rw [hsplit]
  calc
    _ ≤ (prefixUnits:ℝ)/(scale:ℝ)+(periodSquare:ℝ)/(36*99) := add_le_add prefix_upper tail_bound
    _ = (directUpper:ℝ) := by
      unfold directUpper
      push_cast
      norm_num
    _ ≤ _ := by rw [directUpper_exact]; norm_num

#print axioms finite_tail_bound
#print axioms tail_bound
#print axioms D3_actual_bound
end ExactD3
