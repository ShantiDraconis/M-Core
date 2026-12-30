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

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory Filter Set Module End
open scoped ENNReal
set_option maxHeartbeats 1200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance excitedMS : MeasurableSpace (SU N) := borel _
local instance excitedBorel : BorelSpace (SU N) := ⟨rfl⟩
noncomputable local instance excitedMetric : MetricSpace (Matrix N N ℂ) :=
  inferInstanceAs (MetricSpace (N → N → ℂ))
local instance excitedCompact : CompactSpace (SU N) := isCompact_iff_compactSpace.mp compact_su
local instance excitedMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))
local notation "lam" => vacuumEigenvalue (d := d) (L := L) (N := N)
local notation "eps" => doeblinConstant (d := d) (L := L) (N := N)

/-- Actual generalized Doob eigenfunction equation, retaining the ratio
of the excited eigenvalue to the positive vacuum eigenvalue. -/
theorem doob_ratio_eigen (β s : ℝ) (v : CC) (hvne : v ≠ 0)
    {w : XX → ℝ} (hw : ∀ V, transfer β w V = s * w V) (V : XX) :
    markovApply (ν := μ) (doobKernel β v) (fun W => w W / positiveGround β v W) V =
      (s / lam β) * (w V / positiveGround β v V) := by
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

/-- Any continuous real eigenfunction whose normalized eigenvalue lies
strictly between the Doeblin threshold and the vacuum is zero. The proof
uses extrema of the actual positive-ground quotient, not a gap premise. -/
theorem real_eigen_above_doeblin_zero (β s : ℝ) (v : CC) (hvne : v ≠ 0)
    (hv : CTlinear β v = (lam β : ℂ) • v) {w : XX → ℝ} (hwc : Continuous w)
    (hw : ∀ V, transfer β w V = s * w V)
    (hlarge : 1-eps β < s/lam β) (hsmall : s/lam β < 1) :
    ∀ V, w V=0 := by
  let f : XX → ℝ := fun V => w V / positiveGround β v V
  have hfc : Continuous f := hwc.div (positiveGround_continuous β v)
    (fun V => (positiveGround_pos β v hvne V).ne')
  have hne : (univ : Set XX).Nonempty := ⟨fun _ => 1, mem_univ _⟩
  obtain ⟨xmin,hxmin,hmin⟩ := isCompact_univ.exists_isMinOn hne hfc.continuousOn
  obtain ⟨xmax,hxmax,hmax⟩ := isCompact_univ.exists_isMaxOn hne hfc.continuousOn
  have hb : ∀ V : XX, f xmin ≤ f V ∧ f V ≤ f xmax :=
    fun V => ⟨hmin (mem_univ V), hmax (mem_univ V)⟩
  have hfix : ∀ V, markovApply (ν := μ) (doobKernel β v) f V = (s/lam β)*f V :=
    doob_ratio_eigen β s v hvne hw
  have heps := doeblinConstant_le_one β v hvne hv xmin
  have hq : 0 < s/lam β := lt_of_le_of_lt (by linarith) hlarge
  have hh := wilson_doob_oscillation β v hvne hv hfc.measurable hb xmax xmin
  rw [hfix,hfix,← mul_sub,abs_of_nonneg (mul_nonneg hq.le (sub_nonneg.mpr (hb xmax).1))] at hh
  have hd : f xmax = f xmin := by
    by_contra hn
    have hp : 0 < f xmax - f xmin := sub_pos.mpr (lt_of_le_of_ne (hb xmax).1 (fun he => hn he.symm))
    nlinarith [mul_pos (sub_pos.mpr hlarge) hp]
  have hconst (V : XX) : f V=f xmin := le_antisymm ((hb V).2.trans_eq hd) (hb V).1
  have hfixed := hfix xmin
  unfold markovApply at hfixed
  have hi : (∫ y, doobKernel β v xmin y * f y ∂μ) = f xmin := by
    simp_rw [hconst]
    rw [integral_mul_const, doobKernel_total β v hvne hv, one_mul]
  rw [hi] at hfixed
  have hz : f xmin=0 := by
    have he : (1-s/lam β)*f xmin=0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (ne_of_gt hsmall))
  intro V
  have he := hconst V
  rw [hz] at he
  exact (div_eq_zero_iff.mp he).resolve_right (positiveGround_pos β v hvne V).ne'

/-- Continuous representative of any nonzero real eigenvalue, not just
the vacuum. The actual L² vector is preserved almost everywhere. -/
noncomputable def excitedEigenRep (β s : ℝ) (w : CC) (V : XX) : ℂ :=
  Ctransfer β w V / (s : ℂ)

theorem excitedEigenRep_ae (β s : ℝ) (hs : s ≠ 0) (w : CC)
    (hw : CTlinear β w = (s : ℂ) • w) :
    excitedEigenRep β s w =ᵐ[μ] w := by
  have h := CTlp_ae β w
  change CTlinear β w =ᵐ[μ] Ctransfer β w at h
  rw [hw] at h
  filter_upwards [h,Lp.coeFn_smul (s : ℂ) w] with V h1 h2
  rw [h2] at h1
  unfold excitedEigenRep
  rw [← h1]
  change ((s : ℂ) * w V) / (s : ℂ) = _
  have hn : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  field_simp

theorem excitedEigenRep_continuous (β s : ℝ) (w : CC) :
    Continuous (excitedEigenRep β s w) :=
  (kernel_integral_continuous (ν := μ (d := d) (L := L) (N := N))
    (Kbar_continuous (d := d) (L := L) (N := N) β)
    (fun z => Kbar_bound β z.1 z.2) (C2_integrable w)).div_const _

theorem excitedEigenRep_eigen (β s : ℝ) (hs : s ≠ 0) (w : CC)
    (hw : CTlinear β w = (s : ℂ) • w) (V : XX) :
    Ctransfer β (excitedEigenRep β s w) V = (s : ℂ) * excitedEigenRep β s w V := by
  rw [Ctransfer_congr β (excitedEigenRep_ae β s hs w hw) V]
  unfold excitedEigenRep
  have hn : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  field_simp

theorem complex_eigen_above_doeblin_zero (β s : ℝ) (hs : s ≠ 0)
    (v : CC) (hvne : v ≠ 0) (hv : CTlinear β v = (lam β : ℂ) • v)
    (w : CC) (hw : CTlinear β w = (s : ℂ) • w)
    (hlarge : 1-eps β < s/lam β) (hsmall : s/lam β < 1) : w=0 := by
  let r := excitedEigenRep β s w
  have hi : Integrable r μ := (C2_integrable w).congr (excitedEigenRep_ae β s hs w hw).symm
  have hc : Continuous r := excitedEigenRep_continuous β s w
  have hr : ∀ V, transfer β (fun W => (r W).re) V = s * (r V).re := by
    intro V
    rw [← Ctransfer_re_eq β hi V, excitedEigenRep_eigen β s hs w hw]
    simp [Complex.mul_re, r]
  have him : ∀ V, transfer β (fun W => (r W).im) V = s * (r V).im := by
    intro V
    rw [← Ctransfer_im_eq β hi V, excitedEigenRep_eigen β s hs w hw]
    simp [Complex.mul_im, r]
  have hre := real_eigen_above_doeblin_zero β s v hvne hv (Complex.continuous_re.comp hc) hr hlarge hsmall
  have him' := real_eigen_above_doeblin_zero β s v hvne hv (Complex.continuous_im.comp hc) him hlarge hsmall
  have hz (V : XX) : r V=0 := Complex.ext (by simpa using hre V) (by simpa using him' V)
  apply Lp.ext
  filter_upwards [excitedEigenRep_ae β s hs w hw, Lp.coeFn_zero (μ := μ) (p := 2) (E := ℂ)] with V h1 h2
  rw [h2, ← h1]
  exact hz V

/-- An explicit finite-volume SU(N) gap, with its coupling and volume
dependence retained. Compactness alone supplied only strict positivity;
Doeblin's constant now controls the full normalized excited operator norm. -/
theorem wilson_excited_doeblin_bound {β : ℝ} (hb : 0 ≤ β) :
    ‖excitedNormalized (d := d) (L := L) (N := N) β‖ ≤ 1-eps β := by
  let T : CC →L[ℂ] CC := CTlinear β
  let S := excitedTransfer T (CTlinear_isSymmetric β)
  obtain ⟨v,hvne,hv⟩ := CTlinear_top_eigenvector (d := d) (L := L) (N := N) hb
  have heps := doeblinConstant_le_one β v hvne hv (fun _ => 1)
  have ht : 0 < ‖T‖ := vacuumEigenvalue_pos β
  by_contra! hh
  rw [excitedNormalized_norm_exact] at hh
  change 1-eps β < ‖S‖/‖T‖ at hh
  have hSpos : 0 < ‖S‖ := (div_pos_iff_of_pos_right ht).mp
    (lt_of_le_of_lt (by linarith) hh)
  have hSc : IsCompactOperator S := (CTlinear_compact β).restrict'
    ((CTlinear_isSymmetric β).invariant_orthogonalComplement_eigenspace (‖T‖ : ℂ))
  have hSs : S.toLinearMap.IsSymmetric := (CTlinear_isSymmetric β).restrict_invariant
    ((CTlinear_isSymmetric β).invariant_orthogonalComplement_eigenspace (‖T‖ : ℂ))
  have hSp (x : (groundSpace T)ᗮ) : 0 ≤ (inner ℂ x (S x)).re := CTlinear_nonneg hb (x : CC)
  obtain ⟨w,hwne,hw⟩ := positive_compact_top_eigenvector S hSc hSs hSp (norm_pos_iff.mp hSpos)
  have hw' : T (w : CC) = (‖S‖ : ℂ) • (w : CC) := congrArg Subtype.val hw
  have hsmall : ‖S‖ / ‖T‖ < 1 := finite_wilson_gap hb
  have hzero := complex_eigen_above_doeblin_zero β ‖S‖ hSpos.ne' v hvne hv
    (w : CC) hw' hh hsmall
  exact hwne (Subtype.ext hzero)

end ATK.WilsonTransferPositive

#print axioms ATK.WilsonTransferPositive.doob_ratio_eigen
#print axioms ATK.WilsonTransferPositive.real_eigen_above_doeblin_zero
#print axioms ATK.WilsonTransferPositive.excitedEigenRep_ae
#print axioms ATK.WilsonTransferPositive.excitedEigenRep_continuous
#print axioms ATK.WilsonTransferPositive.excitedEigenRep_eigen
#print axioms ATK.WilsonTransferPositive.complex_eigen_above_doeblin_zero
#print axioms ATK.WilsonTransferPositive.wilson_excited_doeblin_bound

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance explicitGapMS : MeasurableSpace (SU N) := borel _
local notation "eps" => doeblinConstant (d := d) (L := L) (N := N)

/-- All constants in the existing ordered plaquette action are retained:
spatial d², crossed 2d, and the diagonal 1. -/
theorem stepBound_exact :
    stepBound d L N = (L : ℝ)^d * ((d : ℝ)+1)^2 * (1 + Fintype.card N) := by
  simp [stepBound, ATK.BoundedWilsonLaw.actionBound, Sitio, Fintype.card_fun, Nat.cast_pow]
  ring

theorem doeblinConstant_exact (β : ℝ) :
    eps β = Real.exp (-2 * |β| * (L : ℝ)^d * ((d : ℝ)+1)^2 * (1 + Fintype.card N)) := by
  unfold doeblinConstant
  rw [stepBound_exact]
  congr 1
  ring

/-- Explicit physical mass lower bound on the genuine lattice operator
for every positive spacing, at every finite volume. -/
theorem wilson_physical_mass_lower {a β : ℝ} (ha : 0 < a) (hb : 0 ≤ β) :
    ((eps β / a : ℝ) : EReal) ≤
      wilsonPhysicalRate (d := d) (L := L) (N := N) a β := by
  have hq := wilson_excited_doeblin_bound (d := d) (L := L) (N := N) hb
  unfold wilsonPhysicalRate
  apply (ATK.YMPhysicalScale.rate_ge_iff_exponential ha (norm_nonneg (excitedNormalized (d := d) (L := L) (N := N) β))).mpr
  apply ATK.YMPhysicalScale.exp_bound_of_linear_defect
  have he : eps β / a * a = eps β := div_mul_cancel₀ _ ha.ne'
  rw [he]
  linarith

/-- The special four-dimensional construction uses d=3 spatial directions.
The explicit Doeblin lower-bound coefficient itself shrinks on a reciprocal
mesh at fixed positive coupling; this is not an upper bound on the true gap. -/
theorem reciprocal_mesh_doeblin_certificate_upper {β : ℝ} (hb : 0 < β) :
    (L : ℝ) * doeblinConstant (d := 3) (L := L) (N := N) β ≤
      1 / (32*β*(1+Fintype.card N)*(L : ℝ)^2) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  rw [doeblinConstant_exact, abs_of_pos hb]
  let z := 32*β*(1+ (Fintype.card N : ℝ))*(L : ℝ)^3
  have hz : 0 < z := by dsimp [z]; positivity
  have he : -2 * β * (L : ℝ)^3 * (((3 : ℕ) : ℝ)+1)^2 * (1+Fintype.card N) = -z := by
    dsimp [z]
    push_cast
    ring
  rw [he, Real.exp_neg]
  have hi : (Real.exp z)⁻¹ ≤ z⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hz (by linarith [Real.add_one_le_exp z])
  calc
    _ ≤ (L : ℝ)*z⁻¹ := mul_le_mul_of_nonneg_left hi hL.le
    _ = _ := by dsimp [z]; field_simp

end ATK.WilsonTransferPositive

#print axioms ATK.WilsonTransferPositive.stepBound_exact
#print axioms ATK.WilsonTransferPositive.doeblinConstant_exact
#print axioms ATK.WilsonTransferPositive.wilson_physical_mass_lower
#print axioms ATK.WilsonTransferPositive.reciprocal_mesh_doeblin_certificate_upper

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory Filter
open scoped ENNReal
variable {N : Type*} [Fintype N] [DecidableEq N]

noncomputable def reciprocalMeshCertificate (β : ℝ) (n : ℕ) : ℝ :=
  letI : NeZero (n+1) := ⟨Nat.succ_ne_zero n⟩
  ((n+1 : ℕ) : ℝ)*doeblinConstant (d := 3) (L := n+1) (N := N) β

theorem reciprocalMeshCertificate_positive (β : ℝ) (n : ℕ) :
    0 < reciprocalMeshCertificate (N := N) β n := by
  unfold reciprocalMeshCertificate
  exact mul_pos (by positivity) (doeblinConstant_pos β)

/-- The known explicit estimate has an exact positive-to-zero trajectory.
It cannot certify a uniform continuum gap, even though each finite
Wilson operator has a certified positive gap. -/
theorem reciprocalMeshCertificate_tendsto_zero {β : ℝ} (hb : 0 < β) :
    Tendsto (reciprocalMeshCertificate (N := N) β) atTop (nhds 0) := by
  let C := 32*β*(1+(Fintype.card N : ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  have ht : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
  have ht2 : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)^2) atTop atTop := by
    simpa only [pow_two] using ht.atTop_mul_atTop₀ ht
  have ht3 : Tendsto (fun n : ℕ => C * ((n+1 : ℕ) : ℝ)^2) atTop atTop := by
    simpa only [mul_comm] using ht2.atTop_mul_const hC
  apply squeeze_zero (fun n => (reciprocalMeshCertificate_positive β n).le) _ (ht3.const_div_atTop 1)
  intro n
  letI : NeZero (n+1) := ⟨Nat.succ_ne_zero n⟩
  exact reciprocal_mesh_doeblin_certificate_upper (L := n+1) (N := N) hb

end ATK.WilsonTransferPositive
#print axioms ATK.WilsonTransferPositive.reciprocalMeshCertificate_positive
#print axioms ATK.WilsonTransferPositive.reciprocalMeshCertificate_tendsto_zero
