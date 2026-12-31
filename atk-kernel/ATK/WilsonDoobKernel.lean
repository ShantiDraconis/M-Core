import ATK.WilsonGroundRepresentative

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 1200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance doobMS : MeasurableSpace (SU N) := borel _
local instance doobMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))
local notation "lam" => vacuumEigenvalue (d := d) (L := L) (N := N)
local notation "bnd" => stepBound d L N
local notation "h" => positiveGround

theorem positiveGround_pos (β : ℝ) (v : CC) (hvne : v ≠ 0) (V : XX) :
    0 < h β v V :=
  (div_pos (Real.exp_pos _) (vacuumEigenvalue_pos β)).trans_le (positiveGround_lower β v hvne V)

noncomputable def doobKernel (β : ℝ) (v : CC) (V W : XX) : ℝ :=
  Kbar β V W * h β v W / (lam β * h β v V)

noncomputable def doeblinConstant (β : ℝ) : ℝ := Real.exp (-2 * (|β| * bnd))

theorem doeblinConstant_pos (β : ℝ) : 0 < doeblinConstant (d := d) (L := L) (N := N) β :=
  Real.exp_pos _

theorem doobKernel_integrable (β : ℝ) (v : CC) (hvne : v ≠ 0)
    (hv : CTlinear β v = (lam β : ℂ) • v) (V : XX) :
    Integrable (doobKernel β v V) μ :=
  (kernel_times_integrable β V (positiveGround_integrable β v hvne hv)).div_const _

theorem doobKernel_total (β : ℝ) (v : CC) (hvne : v ≠ 0)
    (hv : CTlinear β v = (lam β : ℂ) • v) (V : XX) :
    ∫ W, doobKernel β v V W ∂μ = 1 := by
  unfold doobKernel
  rw [integral_div]
  change transfer β (h β v) V / (lam β * h β v V) = 1
  rw [positiveGround_eigen β v hvne hv]
  exact div_self (mul_ne_zero (vacuumEigenvalue_pos β).ne' (positiveGround_pos β v hvne V).ne')

theorem doobKernel_minorization (β : ℝ) (v : CC) (hvne : v ≠ 0) (V W : XX) :
    doeblinConstant (d := d) (L := L) (N := N) β * h β v W ≤ doobKernel β v V W := by
  have hLam := vacuumEigenvalue_pos (d := d) (L := L) (N := N) β
  have hV := positiveGround_pos β v hvne V
  have hW := positiveGround_pos β v hvne W
  have hub := positiveGround_upper β v hvne V
  have hub' : lam β * h β v V ≤ Real.exp (|β| * bnd) := by
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hLam).mp hub)
  unfold doobKernel
  apply (le_div_iff₀ (mul_pos hLam hV)).mpr
  calc
    _ = h β v W * (doeblinConstant (d := d) (L := L) (N := N) β * (lam β * h β v V)) := by ring
    _ ≤ h β v W * (doeblinConstant (d := d) (L := L) (N := N) β * Real.exp (|β| * bnd)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hub' (doeblinConstant_pos β).le) hW.le
    _ = h β v W * Real.exp (-(|β| * bnd)) := by
      unfold doeblinConstant
      rw [← Real.exp_add]
      congr 2
      ring
    _ ≤ Kbar β V W * h β v W := by
      rw [mul_comm (Kbar β V W)]
      exact mul_le_mul_of_nonneg_left (Kbar_lower β V W) hW.le

theorem doobKernel_positive (β : ℝ) (v : CC) (hvne : v ≠ 0) (V W : XX) :
    0 < doobKernel β v V W :=
  (mul_pos (doeblinConstant_pos β) (positiveGround_pos β v hvne W)).trans_le
    (doobKernel_minorization β v hvne V W)

theorem doeblinConstant_le_one (β : ℝ) (v : CC) (hvne : v ≠ 0)
    (hv : CTlinear β v = (lam β : ℂ) • v) (V : XX) :
    doeblinConstant (d := d) (L := L) (N := N) β ≤ 1 := by
  have hh := integral_mono ((positiveGround_integrable β v hvne hv).const_mul (doeblinConstant β))
    (doobKernel_integrable β v hvne hv V) (doobKernel_minorization β v hvne V)
  rw [integral_const_mul, positiveGround_total β v hvne hv, mul_one, doobKernel_total β v hvne hv V] at hh
  exact hh

#print axioms positiveGround_pos
#print axioms doeblinConstant_pos
#print axioms doobKernel_integrable
#print axioms doobKernel_total
#print axioms doobKernel_minorization
#print axioms doobKernel_positive
#print axioms doeblinConstant_le_one
end ATK.WilsonTransferPositive
