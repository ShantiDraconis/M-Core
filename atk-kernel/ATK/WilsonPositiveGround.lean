import ATK.WilsonL2Modulus

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 1200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance posGroundMS : MeasurableSpace (SU N) := borel _
local instance posGroundMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))
local notation "lam" => vacuumEigenvalue (d := d) (L := L) (N := N)

theorem Ctransfer_ofReal (β : ℝ) (f : XX → ℝ) (V : XX) :
    Ctransfer β (fun W => (f W : ℂ)) V = (transfer β f V : ℂ) := by
  unfold Ctransfer transfer
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]

theorem transfer_nonneg (β : ℝ) {f : XX → ℝ} (hf : ∀ W, 0 ≤ f W) (V : XX) :
    0 ≤ transfer β f V :=
  integral_nonneg (fun W => mul_nonneg (Kbar_nonneg β V W) (hf W))

theorem Ctransfer_mod_le (β : ℝ) (f : XX → ℂ) (V : XX) :
    ‖Ctransfer β f V‖ ≤ transfer β (fun W => ‖f W‖) V := by
  unfold Ctransfer transfer
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun W => by
    change ‖(Kbar β V W : ℂ) * f W‖ = Kbar β V W * ‖f W‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Kbar_nonneg β V W)]

theorem CTmodulus_repr (β : ℝ) (f : CC) (V : XX) :
    Ctransfer β (L2_modulus f) V = (transfer β (fun W => ‖f W‖) V : ℂ) := by
  rw [Ctransfer_congr β (L2_modulus_ae f) V, Ctransfer_ofReal]

theorem ground_modulus_eigen (β : ℝ) (v : CC) (hv : CTlinear β v = (lam β : ℂ) • v) :
    CTlinear β (L2_modulus v) = (lam β : ℂ) • L2_modulus v := by
  let g := L2_modulus v
  have hp := vacuumEigenvalue_pos (d := d) (L := L) (N := N) β
  have hv' : ∀ᵐ V ∂(μ (d := d) (L := L) (N := N)), Ctransfer β v V = (lam β : ℂ) * v V := by
    have h := CTlp_ae β v
    change CTlinear β v =ᵐ[μ] Ctransfer β v at h
    rw [hv] at h
    filter_upwards [h, Lp.coeFn_smul (lam β : ℂ) v] with V h1 h2
    exact h1.symm.trans h2
  have hg : CTlinear β g =ᵐ[μ] Ctransfer β g := CTlp_ae β g
  have hmod : g =ᵐ[μ] fun V => (‖v V‖ : ℂ) := L2_modulus_ae v
  have hsm := Lp.coeFn_smul (lam β : ℂ) g
  have hcompare : ∀ᵐ V ∂(μ (d := d) (L := L) (N := N)), 
      ‖((lam β : ℂ) • g) V‖ ≤ ‖CTlinear β g V‖ := by
    filter_upwards [hv', hg, hmod, hsm] with V h1 h2 h3 h4
    rw [h4, h2, CTmodulus_repr β v V]
    change ‖(lam β : ℂ) * g V‖ ≤ ‖(transfer β (fun W => ‖v W‖) V : ℂ)‖
    rw [h3, norm_mul, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hp.le, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (transfer_nonneg β (fun W => norm_nonneg (v W)) V)]
    have h := Ctransfer_mod_le β v V
    rw [h1,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.le] at h
    exact h
  have hn : ‖CTlinear β g‖ ≤ ‖(lam β : ℂ) • g‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.le]
    exact (CTlinear β : CC →L[ℂ] CC).le_opNorm g
  have he := L2_norm_ae_eq_of_le hcompare hn
  apply Lp.ext
  filter_upwards [he,hg,hmod,hsm] with V h1 h2 h3 h4
  rw [h2, CTmodulus_repr β v V, h4] at h1 ⊢
  change ‖(lam β : ℂ) * g V‖ = ‖(transfer β (fun W => ‖v W‖) V : ℂ)‖ at h1
  change (transfer β (fun W => ‖v W‖) V : ℂ) = (lam β : ℂ) * g V
  rw [h3] at h1 ⊢
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp.le, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (transfer_nonneg β (fun W => norm_nonneg (v W)) V)] at h1
  rw [← Complex.ofReal_mul, h1]

theorem transfer_modulus_lower (β : ℝ) (v : CC) (V : XX) :
    Real.exp (-(|β| * stepBound d L N)) * (∫ W, ‖v W‖ ∂μ) ≤
      transfer β (fun W => ‖v W‖) V := by
  unfold transfer
  rw [← integral_const_mul]
  apply integral_mono ((C2_integrable v).norm.const_mul _)
    (kernel_times_integrable β V (C2_integrable v).norm)
  intro W
  exact mul_le_mul_of_nonneg_right (Kbar_lower β V W) (norm_nonneg _)

theorem L2_L1_strict_pos (v : CC) (hv : v ≠ 0) :
    0 < ∫ W, ‖v W‖ ∂μ := by
  have hnn : 0 ≤ ∫ W : XX, ‖v W‖ ∂μ := integral_nonneg (fun W => norm_nonneg (v W))
  apply lt_of_le_of_ne hnn
  intro he
  have hnon : 0 ≤ (fun W : XX => ‖v W‖) := fun W => norm_nonneg _
  have h := (integral_eq_zero_iff_of_nonneg hnon (C2_integrable v).norm).mp he.symm
  apply hv
  apply Lp.ext
  filter_upwards [h, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with W hW h0
  rw [h0]
  exact norm_eq_zero.mp hW

#print axioms Ctransfer_ofReal
#print axioms transfer_nonneg
#print axioms Ctransfer_mod_le
#print axioms CTmodulus_repr
#print axioms ground_modulus_eigen
#print axioms transfer_modulus_lower
#print axioms L2_L1_strict_pos
end ATK.WilsonTransferPositive
