import ATK.D256Tail.FactorPair
open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail
set_option maxHeartbeats 0

theorem ztail_le_geom (j : ℕ) : ztail j ≤ (3:ℝ)/2^(j+2) := by
  have h := (ztail_remainder j 2 (by decide)).2
  have hs := (ztail_summable j).sum_add_tsum_nat_add 1
  unfold ztail
  rw [←hs]
  have he : (∑' n : ℕ, (1:ℝ)/(((n+1+2:ℕ):ℝ)^(j+2))) =
    ∑' n : ℕ, 1/(((n+2+1:ℕ):ℝ)^(j+2)) := by
    apply tsum_congr; intro n; rw [show n+1+2=n+2+1 by omega]
  rw [he]
  simp only [Finset.sum_range_one,Nat.zero_add,Nat.cast_ofNat]
  norm_num only [Nat.cast_ofNat] at h
  have hj : (1:ℝ) ≤ (j:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hh : (1:ℝ)/(((j:ℝ)+1)*2^(j+1)) ≤ 1/2^(j+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [show (0:ℝ)<2^(j+1) by positivity]
  have ee : (1:ℝ)/2^(j+2)+1/2^(j+1)=3/2^(j+2) := by
    rw [show j+2=(j+1)+1 by omega,pow_succ]; ring
  linarith

theorem momentCoeff_abs (e j : ℕ) :
    |zcoef j/((j:ℝ)+e+1)| ≤ (3:ℝ)/2^(j+2) := by
  have hz : 0 ≤ ztail j := tsum_nonneg (fun n => by positivity)
  unfold zcoef
  rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(j:ℝ)+1),abs_pow,
      abs_neg,abs_one,one_pow,mul_one,abs_of_nonneg hz,abs_of_nonneg (by positivity)]
  have hd : (0:ℝ)<(j:ℝ)+e+1 := by positivity
  apply (div_le_iff₀ hd).2
  have H := ztail_le_geom j
  have h0 : (0:ℝ)≤(3:ℝ)/2^(j+2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left H (by positivity : 0≤(j:ℝ)+1),
    mul_nonneg h0 (Nat.cast_nonneg (α:=ℝ) e)]

noncomputable def shiftTerm (n l : ℕ) (v d : ℝ) : ℝ :=
  d^l*v^(n-l)*(Nat.choose n l:ℝ)

noncomputable def momentTaylor (e : ℕ) (v d : ℝ) : ℝ :=
   ∑ j ∈ Finset.range 60, (zcoef j/((j:ℝ)+e+1)) *
      ∑ l ∈ (Finset.range (j+e+2)).filter (fun l => l<11), shiftTerm (j+e+1) l v d

def momentTaylorError (e : ℕ) : ℚ :=
   ∑ j ∈ Finset.range 60, (3:ℚ)/2^(j+2) *
     ∑ l ∈ (Finset.range (j+e+2)).filter (fun l => 11≤l),
       (Nat.choose (j+e+1) l:ℚ)/32^l

theorem momentTaylor_error (e : ℕ) {v d : ℝ} (hv0 : 0≤v) (hv1 : v≤1)
    (hd0 : 0≤d) (hd1 : d≤1/32) :
    |momentPrimitive e 60 (v+d)-momentTaylor e v d| ≤ (momentTaylorError e:ℝ) := by
  have hexp (n : ℕ) : (v+d)^n =
     (∑ l ∈ (Finset.range (n+1)).filter (fun l => l<11),shiftTerm n l v d) +
     (∑ l ∈ (Finset.range (n+1)).filter (fun l => 11≤l),shiftTerm n l v d) := by
    rw [show v+d=d+v by ring,add_pow]
    rw [←Finset.sum_filter_add_sum_filter_not (s:=Finset.range (n+1)) (p:=fun l => l<11)]
    simp [shiftTerm,not_lt]
  unfold momentPrimitive momentTaylor
  rw [←Finset.sum_sub_distrib]
  have hex (j : ℕ) :
    zcoef j*(v+d)^(j+e+1)/((j:ℝ)+e+1) -
    zcoef j/((j:ℝ)+e+1) * ∑ l ∈ (Finset.range (j+e+2)).filter (fun l => l<11),shiftTerm (j+e+1) l v d =
    zcoef j/((j:ℝ)+e+1) * ∑ l ∈ (Finset.range (j+e+2)).filter (fun l => 11≤l),shiftTerm (j+e+1) l v d := by
      rw [hexp (j+e+1)]
      ring
  simp_rw [hex]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold momentTaylorError
  push_cast
  apply Finset.sum_le_sum
  intro j hj
  have hsum : 0 ≤ ∑ l ∈ (Finset.range (j+e+2)).filter (fun l => 11≤l), shiftTerm (j+e+1) l v d :=
    Finset.sum_nonneg (fun l hl => by unfold shiftTerm; positivity)
  rw [abs_mul,abs_of_nonneg hsum]
  apply mul_le_mul (momentCoeff_abs e j) ?_ hsum (by positivity)
  apply Finset.sum_le_sum
  intro l hl
  unfold shiftTerm
  have h1 := pow_le_pow_left₀ hd0 hd1 l
  have h2 : v^(j+e+1-l)≤1 := by exact pow_le_one₀ hv0 hv1
  rw [one_div_pow] at h1
  have H := mul_le_mul h1 h2 (by positivity) (by positivity)
  have H' := mul_le_mul_of_nonneg_right H (show 0≤(Nat.choose (j+e+1) l:ℝ) by positivity)
  convert H' using 1 <;> ring

theorem momentTaylorError_numeric (e : Fin 3) : momentTaylorError e.val ≤ (4:ℚ)/10^16 := by
  fin_cases e <;> decide +kernel

#print axioms ztail_le_geom
#print axioms momentTaylor_error
#print axioms momentTaylorError_numeric
end ATK.D256Tail
