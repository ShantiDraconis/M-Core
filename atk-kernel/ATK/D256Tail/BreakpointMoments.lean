import ATK.D256Tail.SeparatedGramTail
import ATK.GramDois
import Mathlib.Algebra.BigOperators.Module
open MeasureTheory Set Finset intervalIntegral
namespace ATK.D256Tail

noncomputable def zcoef (j : ℕ) : ℝ := ((j:ℝ)+1)*(-1:ℝ)^j*ztail j
noncomputable def contractedPoly (m : ℕ) (u : ℝ) : ℝ :=
    ∑ j ∈ Finset.range m, zcoef j * u^j
noncomputable def momentPrimitive (e m : ℕ) (u : ℝ) : ℝ :=
    ∑ j ∈ Finset.range m, zcoef j * u^(j+e+1)/((j:ℝ)+e+1)

theorem contracted_tail_integral (h k P m : ℕ) :
    separatedTail h k P m =
      ∫ u in (0:ℝ)..1, profile h k P u*contractedPoly m u := by
  unfold contractedPoly
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · unfold separatedTail moment zcoef
    apply Finset.sum_congr rfl
    intro j hj
    have he : (fun u : ℝ => profile h k P u * (((j:ℝ)+1)*(-1:ℝ)^j*ztail j * u^j)) =
        fun u => (((j:ℝ)+1)*(-1:ℝ)^j*ztail j)*(profile h k P u*u^j) := by funext u; ring
    rw [he,intervalIntegral.integral_const_mul]
    ring
  · intro j hj
    exact (profile_integrable h k P).mul_continuousOn (by fun_prop)

theorem contracted_primitive (e m : ℕ) (a z : ℝ) :
    (∫ u in a..z, u^e*contractedPoly m u) =
      momentPrimitive e m z - momentPrimitive e m a := by
  unfold contractedPoly momentPrimitive
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum, ← Finset.sum_sub_distrib]
  · apply Finset.sum_congr rfl
    intro j hj
    have he : (fun u : ℝ => u^e*(zcoef j*u^j)) = fun u => zcoef j*u^(j+e) := by
      funext u
      rw [pow_add]
      ring
    rw [he,intervalIntegral.integral_const_mul,integral_pow]
    push_cast
    ring
  · intro j hj
    exact (show Continuous (fun u : ℝ => u^e*(zcoef j*u^j)) from by fun_prop).intervalIntegrable _ _

/-- One common-period cell with the actual fixed floors. -/
theorem profile_cell (h k p q : ℕ) (hh : 0<h) (hk : 0<k) (u : ℝ)
    (hp : (p:ℝ) ≤ (k:ℝ)*u) (hp1 : (k:ℝ)*u < (p:ℝ)+1)
    (hq : (q:ℝ) ≤ (h:ℝ)*u) (hq1 : (h:ℝ)*u < (q:ℝ)+1) :
    profile h k (h*k) u = ((k:ℝ)*u-p)*((h:ℝ)*u-q) := by
  have hf1 : ⌊(k:ℝ)*u⌋ = (p:ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨hp,hp1⟩
  have hf2 : ⌊(h:ℝ)*u⌋ = (q:ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨hq,hq1⟩
  have hh' : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold profile
  push_cast
  rw [show (h:ℝ)*k*u/h = (k:ℝ)*u by field_simp,show (h:ℝ)*k*u/k = (h:ℝ)*u by field_simp]
  simp [Int.fract,hf1,hf2]

/-- The three antiderivatives used in the integer replay, proved for the actual profile. -/
theorem contracted_profile_cell (h k p q m : ℕ) (hh : 0<h) (hk : 0<k)
    (a z : ℝ) (haz : a ≤ z)
    (hf : ∀ u ∈ Ioo a z, (p:ℝ) ≤ (k:ℝ)*u ∧ (k:ℝ)*u < (p:ℝ)+1 ∧
         (q:ℝ) ≤ (h:ℝ)*u ∧ (h:ℝ)*u < (q:ℝ)+1) :
    (∫ u in a..z, profile h k (h*k) u*contractedPoly m u) =
       ((h:ℝ)*k)*(momentPrimitive 2 m z - momentPrimitive 2 m a)
       - ((h:ℝ)*p+(k:ℝ)*q)*(momentPrimitive 1 m z - momentPrimitive 1 m a)
       + ((p:ℝ)*q)*(momentPrimitive 0 m z - momentPrimitive 0 m a) := by
  have he : (∫ u in a..z, profile h k (h*k) u*contractedPoly m u) =
      ∫ u in a..z, (((h:ℝ)*k)*(u^2*contractedPoly m u)
      - ((h:ℝ)*p+(k:ℝ)*q)*(u^1*contractedPoly m u)
      + ((p:ℝ)*q)*(u^0*contractedPoly m u)) := by
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    rw [Set.uIoo_of_le haz] at hu
    have hu' := hf u hu
    dsimp only
    rw [profile_cell h k p q hh hk u (hu'.1) (hu'.2.1) (hu'.2.2.1) (hu'.2.2.2)]
    ring
  have hc (e : ℕ) : Continuous (fun u : ℝ => u^e*contractedPoly m u) := by
    unfold contractedPoly
    fun_prop
  rw [he,intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    · rw [contracted_primitive,contracted_primitive,contracted_primitive]
    · exact ((hc 2).const_mul _).intervalIntegrable _ _
    · exact ((hc 1).const_mul _).intervalIntegrable _ _
  · exact (((hc 2).const_mul _).sub ((hc 1).const_mul _)).intervalIntegrable _ _
  · exact ((hc 0).const_mul _).intervalIntegrable _ _

/-- Exact jump telescoping used to contract the prefix and tail, derived from Abel's
summation by parts already in Mathlib. -/
theorem telescope_jumps (q F : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), q i*(F (i+1)-F i)) =
    q n*F (n+1)-q 0*F 0 - ∑ i ∈ Finset.range n, (q (i+1)-q i)*F (i+1) := by
  have h := Finset.sum_range_by_parts q (fun i => F (i+1)-F i) (n+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel,Finset.sum_range_sub] at h
  simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,Finset.sum_range_sub] at h
  calc
    _ = (∑ i ∈ Finset.range (n+1), q i*F (i+1)) - ∑ i ∈ Finset.range (n+1), q i*F i := by
      simp_rw [mul_sub,Finset.sum_sub_distrib]
    _ = q n * F (n+1) - q n*F 0 -
        ((∑ i ∈ Finset.range n, (q (i+1)-q i)*F (i+1))-(q n-q 0)*F 0) := h
    _ = _ := by ring

#print axioms contracted_tail_integral
#print axioms contracted_primitive
#print axioms profile_cell
#print axioms contracted_profile_cell
#print axioms telescope_jumps
end ATK.D256Tail
