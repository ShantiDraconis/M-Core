import ATK.NSEnergySafeEntry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Pi.Bounds

open Set Filter Topology Real
open ATK.NSFourierBase ATK.NSEnergySafeEntry ATK.NSEnergia ATK.NSContinua

namespace ATK.NSEnergyScalarObstruction

/-! An exact scalar countermodel to deducing entry from the energy identity,
interpolation, all length-scale L¹ estimates and the enstrophy inequality alone.
It is explicitly not a Fourier solution or a counterexample to Navier–Stokes. -/

noncomputable def z (t : ℝ) := Real.sqrt (1-t)
noncomputable def A (t : ℝ) := 4*z t
noncomputable def E (t : ℝ) := (z t)⁻¹
noncomputable def P (t : ℝ) := 1/(4*(z t)^3)
noncomputable def Lsq (t : ℝ) := (I₁+1)/(2*(z t)^2)

theorem z_pos {t : ℝ} (ht : t<1) : 0<z t := Real.sqrt_pos.mpr (by linarith)
theorem z_square {t : ℝ} (ht : t<1) : (z t)^2=1-t :=
  Real.sq_sqrt (by linarith)

theorem exact_energy {t : ℝ} (ht : t<1) : HasDerivAt A (-2*E t) t := by
  have hd : HasDerivAt (fun s : ℝ => 1-s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h := (hd.sqrt (by linarith : 1-t≠0)).const_mul 4
  convert h using 1
  · rfl
  unfold E z
  field_simp [(z_pos ht).ne', show Real.sqrt (1-t)≠0 from (z_pos ht).ne']
  <;> ring

theorem exact_enstrophy_deriv {t : ℝ} (ht : t<1) :
    HasDerivAt E (1/(2*(z t)^3)) t := by
  have hd : HasDerivAt (fun s : ℝ => 1-s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h := (hd.sqrt (by linarith : 1-t≠0)).inv
    (show Real.sqrt (1-t)≠0 from (z_pos ht).ne')
  convert h using 1
  · rfl
  unfold z
  field_simp [show Real.sqrt (1-t)≠0 from (z_pos ht).ne']
  <;> ring

theorem exact_interpolation {t : ℝ} (ht : t<1) : (E t)^2=A t*P t := by
  unfold E A P
  field_simp [(z_pos ht).ne']

theorem all_scales {t r : ℝ} (ht : t<1) (hr : 0<r) :
    Lsq t ≤ (r^3)⁻¹*(I₁+1)*(A t+r^4*P t) := by
  have hz := z_pos ht
  have hK : 0<I₁+1 := by linarith [I₁_nonneg]
  have h0 : 0≤P t := by unfold P; positivity
  have hA : 0≤A t := by unfold A; positivity
  unfold Lsq
  by_cases h : r≤2*z t
  · have hcube : r^3≤(2*z t)^3 := pow_le_pow_left₀ hr.le h 3
    have hle : 1/(2*(z t)^2) ≤ (r^3)⁻¹*A t := by
      unfold A
      rw [inv_mul_eq_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    calc
      (I₁+1)/(2*(z t)^2) = (I₁+1)*(1/(2*(z t)^2)) := by ring
      _ ≤ (I₁+1)*((r^3)⁻¹*A t) := mul_le_mul_of_nonneg_left hle hK.le
      _ ≤ (r^3)⁻¹*(I₁+1)*(A t+r^4*P t) := by
        have hh : A t ≤ A t+r^4*P t := by linarith [mul_nonneg (show 0≤r^4 by positivity) h0]
        simpa [mul_left_comm,mul_assoc,mul_comm] using
          mul_le_mul_of_nonneg_left hh (show 0≤(r^3)⁻¹*(I₁+1) by positivity)
  · have hle : 1/(2*(z t)^2) ≤ r*P t := by
      unfold P
      field_simp [hz.ne']
      linarith
    calc
      (I₁+1)/(2*(z t)^2) = (I₁+1)*(1/(2*(z t)^2)) := by ring
      _ ≤ (I₁+1)*(r*P t) := mul_le_mul_of_nonneg_left hle hK.le
      _ = (r^3)⁻¹*(I₁+1)*(r^4*P t) := by field_simp [hr.ne']
      _ ≤ (r^3)⁻¹*(I₁+1)*(A t+r^4*P t) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem inequality_deriv {t : ℝ} (ht : t<1) :
    1/(2*(z t)^3) ≤ -(P t) + 16*π^2*Lsq t*E t := by
  have hz := z_pos ht
  have hpi : 1≤π^2 := by nlinarith [Real.pi_gt_three]
  have hK : 1≤I₁+1 := by linarith [I₁_nonneg]
  have hprod : 1≤π^2*(I₁+1) := by nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (sub_nonneg.mpr hK)]
  unfold P Lsq E
  field_simp [hz.ne']
  nlinarith

theorem κ_one_sq_lt_four : (κ 1)^2 < 4 := by
  have hpi : 1≤π^2 := by nlinarith [Real.pi_gt_three]
  have hK : 1≤I₁+1 := by linarith [I₁_nonneg]
  have hprod : 1≤π^2*(I₁+1) := by nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (sub_nonneg.mpr hK)]
  have hpos : 0<κ 1 := κ_pos (by norm_num)
  have hlt : κ 1 < 2 := by
    unfold κ
    apply (div_lt_iff₀ (by positivity [I₁_nonneg])).mpr
    nlinarith
  nlinarith

theorem no_subcritical_slice {t : ℝ} (ht : t<1) : (κ 1)^2 < A t*E t := by
  have he : A t*E t=4 := by unfold A E; field_simp [(z_pos ht).ne']
  rw [he]
  exact κ_one_sq_lt_four

theorem no_energy_window {s t : ℝ} (hst : s≤t) (ht : t<1) :
    (A t)^2+4*(κ 1)^2*(t-s) ≤ (A s)^2 := by
  have hs : s<1 := hst.trans_lt ht
  have htA : (A t)^2=16*(1-t) := by unfold A; rw [mul_pow,z_square ht]; ring
  have hsA : (A s)^2=16*(1-s) := by unfold A; rw [mul_pow,z_square hs]; ring
  rw [htA,hsA]
  nlinarith [mul_nonneg (sub_nonneg.mpr κ_one_sq_lt_four.le) (sub_nonneg.mpr hst)]

/-- The denominator has the exact oriented germ zero from the positive side. -/
theorem z_oriented_zero : Tendsto z (𝓝[<] 1) (𝓝[>] 0) := by
  have hcont : Continuous z := by unfold z; fun_prop
  have hz : z 1=0 := by simp [z]
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · have h := hcont.tendsto 1
    rw [hz] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact z_pos ht

theorem energy_oriented_zero : Tendsto A (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · have h : Tendsto z (𝓝[<] 1) (𝓝 0) :=
      z_oriented_zero.mono_right nhdsWithin_le_nhds
    change Tendsto (fun t => 4*z t) (𝓝[<] 1) (𝓝 0)
    simpa only [mul_zero] using h.const_mul (4:ℝ)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    unfold A
    exact mul_pos (by norm_num) (z_pos ht)

theorem enstrophy_unbounded : Tendsto E (𝓝[<] 1) atTop :=
  tendsto_inv_nhdsGT_zero.comp z_oriented_zero

/-- The scalar obstruction simultaneously satisfies the exact energy law,
interpolation, every scale and evolution inequality but has no subcritical
time and diverges. No assertion about realization by a PDE field is made. -/
theorem scalar_obstruction :
    (∀ t ∈ Ico (0:ℝ) 1, 0<A t ∧ 0<E t ∧ 0<P t ∧ 0<Lsq t ∧
      HasDerivAt A (-2*E t) t ∧ (E t)^2=A t*P t ∧
      (∀ r>0, Lsq t ≤ (r^3)⁻¹*(I₁+1)*(A t+r^4*P t)) ∧
      HasDerivAt E (1/(2*(z t)^3)) t ∧
      1/(2*(z t)^3) ≤ -P t+16*π^2*Lsq t*E t ∧
      (κ 1)^2 < A t*E t) ∧ Tendsto E (𝓝[<] 1) atTop := by
  refine ⟨fun t ht => ?_,enstrophy_unbounded⟩
  have hz := z_pos ht.2
  exact ⟨by unfold A; positivity,by unfold E; positivity,
    by unfold P; positivity,by unfold Lsq; positivity [I₁_nonneg],
    exact_energy ht.2,exact_interpolation ht.2,fun r hr => all_scales ht.2 hr,
    exact_enstrophy_deriv ht.2,inequality_deriv ht.2,no_subcritical_slice ht.2⟩

#print axioms exact_energy
#print axioms exact_enstrophy_deriv
#print axioms exact_interpolation
#print axioms all_scales
#print axioms inequality_deriv
#print axioms κ_one_sq_lt_four
#print axioms no_subcritical_slice
#print axioms no_energy_window
#print axioms z_oriented_zero
#print axioms energy_oriented_zero
#print axioms enstrophy_unbounded
#print axioms scalar_obstruction

end ATK.NSEnergyScalarObstruction
