import ATK.D256Tail.GramTailCertificate
open MeasureTheory Set Filter Topology Finset intervalIntegral
namespace ATK.D256Tail
noncomputable def moment (h k P j : ℕ) : ℝ :=
  ∫ u in (0:ℝ)..1, profile h k P u * u^j
noncomputable def ztail (j : ℕ) : ℝ :=
  ∑' n : ℕ, 1/(((n+2:ℕ):ℝ)^(j+2))
noncomputable def separatedTail (h k P m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (((j:ℝ)+1)*(-1:ℝ)^j*moment h k P j)*ztail j

theorem approximateCell_moments (h k P n m : ℕ) :
    approximateCell h k P n m =
      ∑ j ∈ Finset.range m, (((j:ℝ)+1)*(-1:ℝ)^j/(n:ℝ)^(j+2))*moment h k P j := by
  unfold approximateCell invPartial
  have hf : (fun u : ℝ => profile h k P u * (∑ j ∈ Finset.range m, ((j:ℝ)+1)*(-(u/n))^j)/(n:ℝ)^2) =
      fun u : ℝ => ∑ j ∈ Finset.range m,
        (((j:ℝ)+1)*(-1:ℝ)^j/(n:ℝ)^(j+2))*(profile h k P u*u^j) := by
    funext u
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show -(u/(n:ℝ)) = (-1:ℝ)*u/n by ring,div_pow,mul_pow,pow_add]
    ring
  rw [hf,intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun j hj => by rw [intervalIntegral.integral_const_mul,moment]
  · intro j hj
    exact ((profile_integrable h k P).mul_continuousOn (by fun_prop : ContinuousOn (fun u : ℝ => u^j) _)).const_mul _

theorem ztail_summable (j : ℕ) : Summable (fun n : ℕ => 1/(((n+2:ℕ):ℝ)^(j+2))) :=
  (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow.mpr (by omega))

theorem tail_separated (h k P m : ℕ) :
    (∑' n : ℕ, approximateCell h k P (n+2) m) = separatedTail h k P m := by
  simp_rw [approximateCell_moments]
  have hf (n : ℕ) (j : ℕ) : (((j:ℝ)+1)*(-1:ℝ)^j/((n+2:ℕ):ℝ)^(j+2))*moment h k P j =
      (((j:ℝ)+1)*(-1:ℝ)^j*moment h k P j)*(1/(((n+2:ℕ):ℝ)^(j+2))) := by ring
  simp_rw [hf]
  rw [Summable.tsum_finsetSum]
  · unfold separatedTail ztail
    simp only [tsum_mul_left]
  · intro j hj
    exact (ztail_summable j).mul_left _

theorem separated_tail_certificate (h k P : ℕ) (hh : 0<h) (hk : 0<k)
    (hhP : h∣P) (hkP : k∣P) :
    |(∫ u in Ioi (2:ℝ), profile h k P u/u^2) -
      separatedTail h k P 60| ≤ (1:ℝ)/10^16 := by
  rw [← tail_separated]
  exact actual_tail_certificate h k P hh hk hhP hkP

#print axioms approximateCell_moments
#print axioms tail_separated
#print axioms separated_tail_certificate
end ATK.D256Tail
