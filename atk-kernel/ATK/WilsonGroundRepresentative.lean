import ATK.WilsonPositiveGround

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 1200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance reprMS : MeasurableSpace (SU N) := borel _
local instance reprBorel : BorelSpace (SU N) := ⟨rfl⟩
noncomputable local instance reprMetric : MetricSpace (Matrix N N ℂ) :=
  inferInstanceAs (MetricSpace (N → N → ℂ))
local instance reprCompact : CompactSpace (SU N) := isCompact_iff_compactSpace.mp compact_su
local instance reprMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))
local notation "lam" => vacuumEigenvalue (d := d) (L := L) (N := N)
local notation "bnd" => stepBound d L N

theorem transfer_modulus_eigen_ae (β : ℝ) (v : CC) (hv : CTlinear β v = (lam β : ℂ) • v) :
    ∀ᵐ V : XX ∂μ, transfer β (fun W => ‖v W‖) V = lam β * ‖v V‖ := by
  let g := L2_modulus v
  have h := CTlp_ae β g
  change CTlinear β g =ᵐ[μ] Ctransfer β g at h
  have he : CTlinear β g = (lam β : ℂ) • g := ground_modulus_eigen β v hv
  rw [he] at h
  have hm : g =ᵐ[μ] fun V => (‖v V‖ : ℂ) := L2_modulus_ae v
  filter_upwards [h, Lp.coeFn_smul (lam β : ℂ) g, hm] with V h1 h2 h3
  rw [h2, CTmodulus_repr β v V] at h1
  change (lam β : ℂ) * g V = (transfer β (fun W => ‖v W‖) V : ℂ) at h1
  rw [h3, ← Complex.ofReal_mul] at h1
  exact_mod_cast h1.symm

theorem transfer_modulus_continuous (β : ℝ) (v : CC) :
    Continuous (transfer β (fun W => ‖v W‖)) := by
  have h := kernel_integral_continuous
    (ν := μ (d := d) (L := L) (N := N))
    (Kbar_continuous (d := d) (L := L) (N := N) β)
    (fun z => Kbar_bound β z.1 z.2) (C2_integrable (L2_modulus v))
  have he : (fun V : XX => (integralKernel (ν := μ) (fun z => Kbar β z.1 z.2) (L2_modulus v) V).re) =
      transfer β (fun W => ‖v W‖) := by
    funext V
    change (Ctransfer β (L2_modulus v) V).re = _
    rw [CTmodulus_repr, Complex.ofReal_re]
  rw [← he]
  exact Complex.continuous_re.comp h

noncomputable def positiveGround (β : ℝ) (v : CC) (V : XX) : ℝ :=
  transfer β (fun W => ‖v W‖) V / (lam β * ∫ W, ‖v W‖ ∂μ)

theorem positiveGround_ae (β : ℝ) (v : CC) (hvne : v ≠ 0)
    (hv : CTlinear β v = (lam β : ℂ) • v) :
    positiveGround β v =ᵐ[μ] fun V => ‖v V‖ / (∫ W, ‖v W‖ ∂μ) := by
  filter_upwards [transfer_modulus_eigen_ae β v hv] with V hV
  unfold positiveGround
  rw [hV]
  have hl := (vacuumEigenvalue_pos (d := d) (L := L) (N := N) β).ne'
  have hi := (L2_L1_strict_pos v hvne).ne'
  field_simp <;> rfl

theorem positiveGround_continuous (β : ℝ) (v : CC) : Continuous (positiveGround β v) :=
  (transfer_modulus_continuous β v).div_const _

theorem positiveGround_integrable (β : ℝ) (v : CC) (hvne : v ≠ 0)
    (hv : CTlinear β v = (lam β : ℂ) • v) :
    Integrable (positiveGround β v) μ :=
  ((C2_integrable v).norm.div_const _).congr (positiveGround_ae β v hvne hv).symm

theorem positiveGround_total (β : ℝ) (v : CC) (hvne : v ≠ 0)
    (hv : CTlinear β v = (lam β : ℂ) • v) :
    ∫ V, positiveGround β v V ∂μ = 1 := by
  rw [integral_congr_ae (positiveGround_ae β v hvne hv), integral_div]
  exact div_self (L2_L1_strict_pos v hvne).ne'

theorem positiveGround_lower (β : ℝ) (v : CC) (hvne : v ≠ 0) (V : XX) :
    Real.exp (-(|β| * bnd)) / lam β ≤ positiveGround β v V := by
  unfold positiveGround
  have hl := vacuumEigenvalue_pos (d := d) (L := L) (N := N) β
  have hi := L2_L1_strict_pos v hvne
  apply (le_div_iff₀ (mul_pos hl hi)).mpr
  calc
    _ = Real.exp (-(|β| * bnd)) * (∫ W, ‖v W‖ ∂μ) := by field_simp
    _ ≤ _ := transfer_modulus_lower β v V

theorem positiveGround_upper (β : ℝ) (v : CC) (hvne : v ≠ 0) (V : XX) :
    positiveGround β v V ≤ Real.exp (|β| * bnd) / lam β := by
  unfold positiveGround
  have hl := vacuumEigenvalue_pos (d := d) (L := L) (N := N) β
  have hi := L2_L1_strict_pos v hvne
  apply (div_le_iff₀ (mul_pos hl hi)).mpr
  calc
    _ ≤ Real.exp (|β| * bnd) * (∫ W, ‖v W‖ ∂μ) := by
      have h := transfer_bound β (C2_integrable v).norm V
      simp_rw [abs_of_nonneg (norm_nonneg _)] at h
      exact (le_abs_self _).trans h
    _ = _ := by field_simp

theorem positiveGround_eigen (β : ℝ) (v : CC) (hvne : v ≠ 0)
    (hv : CTlinear β v = (lam β : ℂ) • v) (V : XX) :
    transfer β (positiveGround β v) V = lam β * positiveGround β v V := by
  have h : transfer β (positiveGround β v) V =
      transfer β (fun W => ‖v W‖ / (∫ W, ‖v W‖ ∂μ)) V :=
    transfer_congr β (positiveGround_ae β v hvne hv) V
  rw [h]
  unfold transfer positiveGround
  simp_rw [← mul_div_assoc]
  rw [integral_div]
  have hl := (vacuumEigenvalue_pos (d := d) (L := L) (N := N) β).ne'
  have hi := (L2_L1_strict_pos v hvne).ne'
  field_simp <;> rfl

theorem positiveGround_invariant (β : ℝ) (v : CC) (h : H (d := d) (L := L) (N := N)) (V : XX) :
    positiveGround β v (acaoP h V) = positiveGround β v V := by
  unfold positiveGround
  rw [transfer_invariant]

#print axioms transfer_modulus_eigen_ae
#print axioms transfer_modulus_continuous
#print axioms positiveGround_ae
#print axioms positiveGround_continuous
#print axioms positiveGround_integrable
#print axioms positiveGround_total
#print axioms positiveGround_lower
#print axioms positiveGround_upper
#print axioms positiveGround_eigen
#print axioms positiveGround_invariant
end ATK.WilsonTransferPositive
