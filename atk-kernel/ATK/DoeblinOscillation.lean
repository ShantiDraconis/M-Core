import ATK.WilsonDoobKernel

namespace ATK.WilsonTransferPositive
open MeasureTheory Filter Set
open scoped ENNReal
set_option maxHeartbeats 1200000
section Generic
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

noncomputable def markovApply (P : Y → Y → ℝ) (f : Y → ℝ) (x : Y) : ℝ :=
  ∫ y, P x y * f y ∂ν

theorem abs_bound_between {f : Y → ℝ} {m M : ℝ}
    (hf : ∀ x, m ≤ f x ∧ f x ≤ M) (x : Y) :
    |f x| ≤ max |m| |M| := by
  rw [abs_le]
  constructor
  · have hm := (neg_abs_le m).trans (hf x).1
    have h := le_max_left |m| |M|
    linarith
  · exact (hf x).2.trans ((le_abs_self M).trans (le_max_right _ _))

theorem doeblin_residual_bounds {P : Y → Y → ℝ} {u : Y → ℝ} {c : ℝ}
    (hP : ∀ x, Integrable (P x) ν) (hu : Integrable u ν)
    (hPt : ∀ x, ∫ y, P x y ∂ν = 1) (hut : ∫ y, u y ∂ν = 1)
    (hminor : ∀ x y, c * u y ≤ P x y)
    {f : Y → ℝ} (hf : Measurable f) {m M : ℝ} (hbounds : ∀ y, m ≤ f y ∧ f y ≤ M) (x : Y) :
    c * (∫ y, u y * f y ∂ν) + (1-c)*m ≤ markovApply (ν := ν) P f x ∧
    markovApply (ν := ν) P f x ≤ c * (∫ y, u y * f y ∂ν) + (1-c)*M := by
  let R : Y → ℝ := fun y => P x y - c * u y
  have hR : Integrable R ν := (hP x).sub (hu.const_mul _)
  have hRt : ∫ y, R y ∂ν = 1-c := by
    unfold R
    rw [integral_sub (hP x) (hu.const_mul c), integral_const_mul, hPt, hut, mul_one]
  have hRpos (y : Y) : 0 ≤ R y := sub_nonneg.mpr (hminor x y)
  have huf : Integrable (fun y => u y * f y) ν :=
    hu.mul_bdd hf.aestronglyMeasurable (ae_of_all _ (abs_bound_between hbounds))
  have hRf : Integrable (fun y => R y * f y) ν :=
    hR.mul_bdd hf.aestronglyMeasurable (ae_of_all _ (abs_bound_between hbounds))
  have hsplit : markovApply (ν := ν) P f x =
      c * (∫ y, u y * f y ∂ν) + ∫ y, R y * f y ∂ν := by
    unfold markovApply
    rw [← integral_const_mul, ← integral_add (huf.const_mul c) hRf]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp [R]; ring
  rw [hsplit]
  constructor
  · have hl := integral_mono (hR.mul_const m) hRf (fun y =>
      mul_le_mul_of_nonneg_left (hbounds y).1 (hRpos y))
    rw [integral_mul_const, hRt] at hl
    linarith
  · have hu' := integral_mono hRf (hR.mul_const M) (fun y =>
      mul_le_mul_of_nonneg_left (hbounds y).2 (hRpos y))
    rw [integral_mul_const, hRt] at hu'
    linarith

theorem doeblin_oscillation {P : Y → Y → ℝ} {u : Y → ℝ} {c : ℝ}
    (hP : ∀ x, Integrable (P x) ν) (hu : Integrable u ν)
    (hPt : ∀ x, ∫ y, P x y ∂ν = 1) (hut : ∫ y, u y ∂ν = 1)
    (hminor : ∀ x y, c * u y ≤ P x y)
    {f : Y → ℝ} (hf : Measurable f) {m M : ℝ} (hbounds : ∀ y, m ≤ f y ∧ f y ≤ M) (x z : Y) :
    |markovApply (ν := ν) P f x - markovApply (ν := ν) P f z| ≤ (1-c)*(M-m) := by
  have hx := doeblin_residual_bounds hP hu hPt hut hminor hf hbounds x
  have hz := doeblin_residual_bounds hP hu hPt hut hminor hf hbounds z
  apply abs_le.mpr
  constructor <;> nlinarith [hx.1,hx.2,hz.1,hz.2]

theorem doeblin_fixed_constant {P : Y → Y → ℝ} {u : Y → ℝ} {c : ℝ}
    (hc : 0 < c) (hP : ∀ x, Integrable (P x) ν) (hu : Integrable u ν)
    (hPt : ∀ x, ∫ y, P x y ∂ν = 1) (hut : ∫ y, u y ∂ν = 1)
    (hminor : ∀ x y, c * u y ≤ P x y)
    {f : Y → ℝ} (hf : Measurable f) (hfixed : ∀ x, markovApply (ν := ν) P f x = f x)
    (xmin xmax : Y) (hbounds : ∀ y, f xmin ≤ f y ∧ f y ≤ f xmax) :
    ∀ x, f x = f xmin := by
  have hh := doeblin_oscillation hP hu hPt hut hminor hf hbounds xmax xmin
  rw [hfixed, hfixed, abs_of_nonneg (sub_nonneg.mpr (hbounds xmax).1)] at hh
  have he : f xmax = f xmin := by
    by_contra! hne
    have hp : 0 < f xmax - f xmin := sub_pos.mpr (lt_of_le_of_ne (hbounds xmax).1 (Ne.symm hne))
    nlinarith [mul_pos hc hp]
  intro x
  exact le_antisymm ((hbounds x).2.trans_eq he) (hbounds x).1
end Generic

open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance oscMS : MeasurableSpace (SU N) := borel _
local instance oscMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))
local notation "lam" => vacuumEigenvalue (d := d) (L := L) (N := N)

theorem wilson_doob_oscillation (β : ℝ) (v : CC) (hvne : v ≠ 0)
    (hv : CTlinear β v = (lam β : ℂ) • v)
    {f : XX → ℝ} (hf : Measurable f) {m M : ℝ}
    (hbounds : ∀ V, m ≤ f V ∧ f V ≤ M) (V W : XX) :
    |markovApply (ν := μ) (doobKernel β v) f V - markovApply (ν := μ) (doobKernel β v) f W| ≤
      (1-doeblinConstant (d := d) (L := L) (N := N) β)*(M-m) :=
  doeblin_oscillation (doobKernel_integrable β v hvne hv) (positiveGround_integrable β v hvne hv)
    (doobKernel_total β v hvne hv) (positiveGround_total β v hvne hv)
    (doobKernel_minorization β v hvne) hf hbounds V W

theorem wilson_doob_fixed_constant (β : ℝ) (v : CC) (hvne : v ≠ 0)
    (hv : CTlinear β v = (lam β : ℂ) • v)
    {f : XX → ℝ} (hf : Measurable f)
    (hfixed : ∀ V, markovApply (ν := μ) (doobKernel β v) f V = f V)
    (xmin xmax : XX) (hbounds : ∀ V, f xmin ≤ f V ∧ f V ≤ f xmax) :
    ∀ V, f V = f xmin :=
  doeblin_fixed_constant (doeblinConstant_pos β) (doobKernel_integrable β v hvne hv)
    (positiveGround_integrable β v hvne hv) (doobKernel_total β v hvne hv)
    (positiveGround_total β v hvne hv) (doobKernel_minorization β v hvne) hf hfixed xmin xmax hbounds

#print axioms abs_bound_between
#print axioms doeblin_residual_bounds
#print axioms doeblin_oscillation
#print axioms doeblin_fixed_constant
#print axioms wilson_doob_oscillation
#print axioms wilson_doob_fixed_constant
end ATK.WilsonTransferPositive
