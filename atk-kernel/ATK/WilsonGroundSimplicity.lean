import ATK.DoeblinOscillation

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory Filter Set
open scoped ENNReal
set_option maxHeartbeats 1200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance simpleMS : MeasurableSpace (SU N) := borel _
local instance simpleBorel : BorelSpace (SU N) := ⟨rfl⟩
noncomputable local instance simpleMetric : MetricSpace (Matrix N N ℂ) :=
  inferInstanceAs (MetricSpace (N → N → ℂ))
local instance simpleCompact : CompactSpace (SU N) := isCompact_iff_compactSpace.mp compact_su
local instance simpleMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))
local notation "lam" => vacuumEigenvalue (d := d) (L := L) (N := N)

theorem doob_ratio_fixed (β : ℝ) (v : CC) (hvne : v ≠ 0)
    {w : XX → ℝ} (hw : ∀ V, transfer β w V = lam β * w V) (V : XX) :
    markovApply (ν := μ) (doobKernel β v) (fun W => w W / positiveGround β v W) V =
      w V / positiveGround β v V := by
  unfold markovApply doobKernel
  have he : (fun W : XX => Kbar β V W * positiveGround β v W / (lam β * positiveGround β v V) *
        (w W / positiveGround β v W)) =
      fun W => (Kbar β V W * w W) / (lam β * positiveGround β v V) := by
    funext W
    have hV := (positiveGround_pos β v hvne V).ne'
    have hW := (positiveGround_pos β v hvne W).ne'
    have hL := (vacuumEigenvalue_pos (d := d) (L := L) (N := N) β).ne'
    field_simp
  rw [he, integral_div]
  change transfer β w V / (lam β * positiveGround β v V) = _
  rw [hw]
  have hV := (positiveGround_pos β v hvne V).ne'
  have hL := (vacuumEigenvalue_pos (d := d) (L := L) (N := N) β).ne'
  field_simp

theorem real_ground_simple (β : ℝ) (v : CC) (hvne : v ≠ 0)
    (hv : CTlinear β v = (lam β : ℂ) • v) {w : XX → ℝ} (hwc : Continuous w)
    (hw : ∀ V, transfer β w V = lam β * w V) :
    ∃ c : ℝ, ∀ V, w V = c * positiveGround β v V := by
  let f : XX → ℝ := fun V => w V / positiveGround β v V
  have hfc : Continuous f := hwc.div (positiveGround_continuous β v)
    (fun V => (positiveGround_pos β v hvne V).ne')
  have hne : (univ : Set XX).Nonempty := ⟨fun _ => 1, mem_univ _⟩
  obtain ⟨xmin,hxmin,hmin⟩ := isCompact_univ.exists_isMinOn hne hfc.continuousOn
  obtain ⟨xmax,hxmax,hmax⟩ := isCompact_univ.exists_isMaxOn hne hfc.continuousOn
  have hb : ∀ V : XX, f xmin ≤ f V ∧ f V ≤ f xmax :=
    fun V => ⟨hmin (mem_univ V), hmax (mem_univ V)⟩
  have hfix : ∀ V, markovApply (ν := μ) (doobKernel β v) f V = f V :=
    doob_ratio_fixed β v hvne hw
  have hh := wilson_doob_fixed_constant β v hvne hv hfc.measurable hfix xmin xmax hb
  refine ⟨f xmin, fun V => ?_⟩
  exact (div_eq_iff (positiveGround_pos β v hvne V).ne').mp (hh V)

noncomputable def groundContinuousRep (β : ℝ) (w : CC) (V : XX) : ℂ :=
  Ctransfer β w V / (lam β : ℂ)

theorem groundContinuousRep_ae (β : ℝ) (w : CC)
    (hw : CTlinear β w = (lam β : ℂ) • w) :
    groundContinuousRep β w =ᵐ[μ] w := by
  have h := CTlp_ae β w
  change CTlinear β w =ᵐ[μ] Ctransfer β w at h
  rw [hw] at h
  filter_upwards [h,Lp.coeFn_smul (lam β : ℂ) w] with V h1 h2
  rw [h2] at h1
  unfold groundContinuousRep
  rw [← h1]
  change ((lam β : ℂ) * w V) / (lam β : ℂ) = _
  have hn : (lam β : ℂ) ≠ 0 := by exact_mod_cast (vacuumEigenvalue_pos (d := d) (L := L) (N := N) β).ne'
  field_simp

theorem groundContinuousRep_continuous (β : ℝ) (w : CC) : Continuous (groundContinuousRep β w) :=
  (kernel_integral_continuous (ν := μ (d := d) (L := L) (N := N))
    (Kbar_continuous (d := d) (L := L) (N := N) β)
    (fun z => Kbar_bound β z.1 z.2) (C2_integrable w)).div_const _

theorem groundContinuousRep_eigen (β : ℝ) (w : CC)
    (hw : CTlinear β w = (lam β : ℂ) • w) (V : XX) :
    Ctransfer β (groundContinuousRep β w) V = (lam β : ℂ) * groundContinuousRep β w V := by
  rw [Ctransfer_congr β (groundContinuousRep_ae β w hw) V]
  unfold groundContinuousRep
  have hn : (lam β : ℂ) ≠ 0 := by exact_mod_cast (vacuumEigenvalue_pos (d := d) (L := L) (N := N) β).ne'
  field_simp

theorem Ctransfer_re_eq (β : ℝ) {f : XX → ℂ} (hf : Integrable f μ) (V : XX) :
    (Ctransfer β f V).re = transfer β (fun W => (f W).re) V := by
  unfold Ctransfer transfer
  rw [← show (∫ W : XX, ((Kbar β V W : ℂ) * f W).re ∂μ) =
      (∫ W : XX, (Kbar β V W : ℂ) * f W ∂μ).re from integral_re (Ckernel_times_integrable β V hf)]
  apply integral_congr_ae
  exact ae_of_all _ fun W => by simp [Complex.mul_re]

theorem Ctransfer_im_eq (β : ℝ) {f : XX → ℂ} (hf : Integrable f μ) (V : XX) :
    (Ctransfer β f V).im = transfer β (fun W => (f W).im) V := by
  unfold Ctransfer transfer
  rw [← show (∫ W : XX, ((Kbar β V W : ℂ) * f W).im ∂μ) =
      (∫ W : XX, (Kbar β V W : ℂ) * f W ∂μ).im from integral_im (Ckernel_times_integrable β V hf)]
  apply integral_congr_ae
  exact ae_of_all _ fun W => by simp [Complex.mul_im]

theorem complex_ground_simple_repr (β : ℝ) (v : CC) (hvne : v ≠ 0)
    (hv : CTlinear β v = (lam β : ℂ) • v)
    (w : CC) (hw : CTlinear β w = (lam β : ℂ) • w) :
    ∃ z : ℂ, ∀ V, groundContinuousRep β w V = z * (positiveGround β v V : ℂ) := by
  let r := groundContinuousRep β w
  have hi : Integrable r μ := (C2_integrable w).congr (groundContinuousRep_ae β w hw).symm
  have hc : Continuous r := groundContinuousRep_continuous β w
  have hr : ∀ V, transfer β (fun W => (r W).re) V = lam β * (r V).re := by
    intro V
    rw [← Ctransfer_re_eq β hi V, groundContinuousRep_eigen β w hw]
    simp [Complex.mul_re, r]
  have him : ∀ V, transfer β (fun W => (r W).im) V = lam β * (r V).im := by
    intro V
    rw [← Ctransfer_im_eq β hi V, groundContinuousRep_eigen β w hw]
    simp [Complex.mul_im, r]
  obtain ⟨a,ha⟩ := real_ground_simple β v hvne hv (Complex.continuous_re.comp hc) hr
  obtain ⟨b,hb⟩ := real_ground_simple β v hvne hv (Complex.continuous_im.comp hc) him
  refine ⟨⟨a,b⟩,fun V => ?_⟩
  apply Complex.ext
  · simpa [Complex.mul_re] using ha V
  · simpa [Complex.mul_im] using hb V

#print axioms doob_ratio_fixed
#print axioms real_ground_simple
#print axioms groundContinuousRep_ae
#print axioms groundContinuousRep_continuous
#print axioms groundContinuousRep_eigen
#print axioms Ctransfer_re_eq
#print axioms Ctransfer_im_eq
#print axioms complex_ground_simple_repr
end ATK.WilsonTransferPositive
