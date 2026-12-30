import ATK.WilsonFiniteSpectralGap
import ATK.WilsonGroundNormalization
import ATK.YMPhysicalScale

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance finiteDecayMS : MeasurableSpace (SU N) := borel _
local instance finiteDecayMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))

noncomputable def genericExcitedNormalized {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (hs : T.toLinearMap.IsSymmetric) :
    (groundSpace T)ᗮ →L[ℂ] (groundSpace T)ᗮ :=
  (‖T‖ : ℂ)⁻¹ • excitedTransfer T hs

theorem genericExcitedNormalized_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (hs : T.toLinearMap.IsSymmetric) :
    ‖genericExcitedNormalized T hs‖ ≤ ‖excitedTransfer T hs‖ / ‖T‖ := by
  unfold genericExcitedNormalized
  calc
    _ ≤ ‖(‖T‖ : ℂ)⁻¹‖ * ‖excitedTransfer T hs‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    _ = _ := by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; ring


noncomputable def excitedNormalized (β : ℝ) :
    (groundSpace (CTlinear β : CC →L[ℂ] CC))ᗮ →L[ℂ] (groundSpace (CTlinear β : CC →L[ℂ] CC))ᗮ :=
  genericExcitedNormalized (CTlinear β) (CTlinear_isSymmetric β)

theorem excitedNormalized_norm (β : ℝ) :
    ‖excitedNormalized (d := d) (L := L) (N := N) β‖ ≤
      ‖excitedTransfer (CTlinear β : CC →L[ℂ] CC) (CTlinear_isSymmetric β)‖ /
        ‖(CTlinear β : CC →L[ℂ] CC)‖ := by
  exact genericExcitedNormalized_norm _ _

theorem excitedNormalized_norm_lt_one {β : ℝ} (hb : 0 ≤ β) :
    ‖excitedNormalized (d := d) (L := L) (N := N) β‖ < 1 := by
  exact (excitedNormalized_norm (d := d) (L := L) (N := N) β).trans_lt (finite_wilson_gap hb)

/-- Finite-cutoff time decay on the complement of the complete top eigenspace.
    The rate may depend on cutoff, volume and coupling. -/
theorem finite_wilson_decay {β a : ℝ} (hb : 0 ≤ β) (ha : 0 < a) :
    ∃ m : ℝ, 0 < m ∧ ∀ n : ℕ,
      ‖(excitedNormalized (d := d) (L := L) (N := N) β)^n‖ ≤
        Real.exp (-a*m*n) := by
  let S := excitedNormalized (d := d) (L := L) (N := N) β
  let q := (1 + ‖S‖)/2
  have hS : ‖S‖ < 1 := excitedNormalized_norm_lt_one hb
  have hq0 : 0 < q := by dsimp [q]; linarith [norm_nonneg S]
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hSq : ‖S‖ ≤ q := by dsimp [q]; linarith
  let m := -Real.log q / a
  have hm : 0 < m := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) ha
  refine ⟨m,hm,?_⟩
  intro n
  change ‖S^n‖ ≤ Real.exp (-a*m*n)
  have harg : -a*m*(n:ℝ) = Real.log q*n := by
    dsimp [m]
    field_simp
  rw [harg, mul_comm, Real.exp_nat_mul, Real.exp_log hq0]
  cases n with
  | zero =>
    simp only [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n =>
    exact (norm_pow_le' S (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg S) hSq _)

#print axioms excitedNormalized_norm
#print axioms excitedNormalized_norm_lt_one
#print axioms finite_wilson_decay
end ATK.WilsonTransferPositive

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory Module End
open scoped ENNReal ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance exactDecayMS : MeasurableSpace (SU N) := borel _
local instance exactDecayMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local instance exactDecayEta : IsProbabilityMeasure (η (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold η
  infer_instance
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))
local notation "XX" => X (d := d) (L := L) (N := N)

/-- Exact normalized spectral radius, not only an upper estimate. -/
theorem excitedNormalized_norm_exact (β : ℝ) :
    ‖excitedNormalized (d := d) (L := L) (N := N) β‖ =
      ‖excitedTransfer (CTlinear β : CC →L[ℂ] CC) (CTlinear_isSymmetric β)‖ /
        ‖(CTlinear β : CC →L[ℂ] CC)‖ := by
  let T : CC →L[ℂ] CC := CTlinear β
  let S := excitedTransfer T (CTlinear_isSymmetric β)
  have hp : 0 < ‖T‖ := norm_pos_iff.mpr (CTlinear_ne_zero β)
  have hn : (‖T‖ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  apply le_antisymm
  · exact excitedNormalized_norm β
  · change ‖S‖ / ‖T‖ ≤ ‖(‖T‖ : ℂ)⁻¹ • S‖
    have he : (‖T‖ : ℂ) • ((‖T‖ : ℂ)⁻¹ • S) = S := by
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hh := ContinuousLinearMap.opNorm_smul_le (‖T‖ : ℂ) ((‖T‖ : ℂ)⁻¹ • S)
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at hh
    exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using hh)

noncomputable def wilsonPhysicalRate (a β : ℝ) : EReal :=
  ATK.YMPhysicalScale.exactRate a
    ‖excitedNormalized (d := d) (L := L) (N := N) β‖

theorem wilsonPhysicalRate_pos {a β : ℝ} (ha : 0 < a) (hb : 0 ≤ β) :
    0 < wilsonPhysicalRate (d := d) (L := L) (N := N) a β := by
  unfold wilsonPhysicalRate
  exact (ATK.YMPhysicalScale.rate_pos_iff ha (norm_nonneg (excitedNormalized (d := d) (L := L) (N := N) β))).mpr
    (excitedNormalized_norm_lt_one hb)

theorem wilsonPhysicalRate_exact {a β m : ℝ} (ha : 0 < a) :
    (m : EReal) ≤ wilsonPhysicalRate (d := d) (L := L) (N := N) a β ↔
    ∀ n : ℕ,
      ‖(excitedNormalized (d := d) (L := L) (N := N) β)^n‖ ≤
        Real.exp (-a*m*n) :=
  ATK.YMPhysicalScale.rate_iff_all_powers _ ha

/-- No artificial midpoint q'=(1+q)/2 is needed; the exact norm gives
the maximal finite exponential rate, if the excitation survives. -/
theorem finite_wilson_decay_optimal {a β : ℝ} (ha : 0 < a)
    (hq : 0 < ‖excitedNormalized (d := d) (L := L) (N := N) β‖) (m : ℝ) :
    (∀ n : ℕ, ‖(excitedNormalized (d := d) (L := L) (N := N) β)^n‖ ≤
      Real.exp (-a*m*n)) ↔
    m ≤ -Real.log ‖excitedNormalized (d := d) (L := L) (N := N) β‖ / a := by
  rw [← wilsonPhysicalRate_exact ha, wilsonPhysicalRate,
    ATK.YMPhysicalScale.exactRate_survives _ _ hq, EReal.coe_le_coe_iff]

/-- The actual averaged SU(N) kernel at zero coupling has mass one;
no finite numerical tolerance is involved. -/
theorem Kbar_zero_exact (V W : XX) : Kbar 0 V W = 1 := by
  simp [Kbar, K]

theorem Ctransfer_zero_exact (f : XX → ℂ) (V : XX) :
    Ctransfer 0 f V = ∫ W, f W ∂μ := by
  unfold Ctransfer
  simp only [Kbar_zero_exact, Complex.ofReal_one, one_mul]

/-- At beta=0 the true finite Wilson transfer is the constant averaging
projection. Its idempotence follows from the Haar probability integral. -/
theorem CTlinear_zero_idempotent (f : CC) :
    CTlinear 0 (CTlinear 0 f) = CTlinear 0 f := by
  change CTlp 0 (CTlp 0 f) = CTlp 0 f
  have hi : (∫ W, CTlp 0 f W ∂μ) = ∫ W, f W ∂μ := by
    calc
      _ = ∫ _ : XX, (∫ W, f W ∂μ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [CTlp_ae 0 f] with V h
        rw [h, Ctransfer_zero_exact]
      _ = _ := by simp
  apply Lp.ext
  filter_upwards [CTlp_ae 0 (CTlp 0 f), CTlp_ae 0 f] with V h1 h2
  rw [h1, h2, Ctransfer_zero_exact, Ctransfer_zero_exact, hi]

theorem CTlinear_zero_norm : ‖(CTlinear (d := d) (L := L) (N := N) 0 : CC →L[ℂ] CC)‖ = 1 := by
  let T : CC →L[ℂ] CC := CTlinear 0
  obtain ⟨v,hv,he⟩ := CTlinear_top_eigenvector (d := d) (L := L) (N := N) (β := 0) (by norm_num)
  change T v = (‖T‖ : ℂ) • v at he
  have hh : T (T v) = T v := CTlinear_zero_idempotent v
  rw [he, map_smul, he] at hh
  have hn := congrArg norm hh
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg T)] at hn
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hTp : 0 < ‖T‖ := norm_pos_iff.mpr (CTlinear_ne_zero 0)
  have hmul : ‖T‖*(‖T‖*‖v‖) = ‖T‖*‖v‖ := hn
  change ‖T‖ = 1
  have hh' : ‖T‖ * ‖v‖ = ‖v‖ := mul_left_cancel₀ hTp.ne' hmul
  exact mul_right_cancel₀ hvp.ne' (hh'.trans (one_mul _).symm)

/-- The exact killed excited sector occurs at beta=0. This verifies the
extended positive-infinite rate branch on the original Wilson operator,
but does not identify it with a nontrivial continuum gauge theory. -/
theorem excitedNormalized_zero_coupling :
    excitedNormalized (d := d) (L := L) (N := N) 0 = 0 := by
  let T : CC →L[ℂ] CC := CTlinear 0
  have hn : ‖T‖=1 := CTlinear_zero_norm
  have hE : excitedTransfer T (CTlinear_isSymmetric 0) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    change T (v : CC) = 0
    have hg : T (v : CC) ∈ groundSpace T := by
      apply mem_eigenspace_iff.mpr
      rw [hn, Complex.ofReal_one, one_smul]
      exact CTlinear_zero_idempotent (v : CC)
    have ho : T (v : CC) ∈ (groundSpace T)ᗮ :=
      (excitedTransfer T (CTlinear_isSymmetric 0) v).property
    exact inner_self_eq_zero.mp ((groundSpace T).inner_right_of_mem_orthogonal hg ho)
  unfold excitedNormalized genericExcitedNormalized
  change (‖T‖ : ℂ)⁻¹ • excitedTransfer T (CTlinear_isSymmetric 0) = 0
  rw [hE]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_zero]

theorem wilsonPhysicalRate_zero_coupling (a : ℝ) :
    wilsonPhysicalRate (d := d) (L := L) (N := N) a 0 = ⊤ := by
  rw [wilsonPhysicalRate, excitedNormalized_zero_coupling, ContinuousLinearMap.opNorm_zero,
    ATK.YMPhysicalScale.exactRate_annihilation]

end ATK.WilsonTransferPositive

#print axioms ATK.WilsonTransferPositive.excitedNormalized_norm_exact
#print axioms ATK.WilsonTransferPositive.wilsonPhysicalRate_pos
#print axioms ATK.WilsonTransferPositive.wilsonPhysicalRate_exact
#print axioms ATK.WilsonTransferPositive.finite_wilson_decay_optimal
#print axioms ATK.WilsonTransferPositive.Kbar_zero_exact
#print axioms ATK.WilsonTransferPositive.Ctransfer_zero_exact
#print axioms ATK.WilsonTransferPositive.CTlinear_zero_idempotent
#print axioms ATK.WilsonTransferPositive.CTlinear_zero_norm
#print axioms ATK.WilsonTransferPositive.excitedNormalized_zero_coupling
#print axioms ATK.WilsonTransferPositive.wilsonPhysicalRate_zero_coupling

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1200000
variable {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance familyDecayMS : MeasurableSpace (SU N) := borel _

/-- Genuine Wilson contraction indexed by independent lattice volumes,
spacings, and couplings. The finite volume may grow without bound. -/
theorem uniform_wilson_decay_iff_linear_defect {I : Type*}
    (L : I → ℕ) [∀ i, NeZero (L i)]
    (a β : I → ℝ) (A : ℝ) (ha : ∀ i, 0 < a i)
    (hA : ∀ i, a i ≤ A) (hAn : 0 ≤ A) :
    (∃ m : ℝ, 0 < m ∧ ∀ (i : I) (n : ℕ),
      ‖(excitedNormalized (d := d) (L := L i) (N := N) (β i))^n‖ ≤
        Real.exp (-a i*m*n)) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ i,
      c*a i ≤ 1 - ‖excitedNormalized (d := d) (L := L i) (N := N) (β i)‖ := by
  let q : I → ℝ := fun i =>
    ‖excitedNormalized (d := d) (L := L i) (N := N) (β i)‖
  have hq : ∀ i, 0 ≤ q i := fun i => norm_nonneg (excitedNormalized (d := d) (L := L i) (N := N) (β i))
  have h := ATK.YMPhysicalScale.uniform_rate_iff_linear_defect a q A ha hA hq hAn
  constructor
  · rintro ⟨m,hm,hd⟩
    apply h.mp
    exact ⟨m,hm,fun i => (wilsonPhysicalRate_exact (d := d) (L := L i) (N := N) (ha i)).mpr (hd i)⟩
  · intro hc
    obtain ⟨m,hm,hr⟩ := h.mpr hc
    exact ⟨m,hm,fun i => (wilsonPhysicalRate_exact (d := d) (L := L i) (N := N) (ha i)).mp (hr i)⟩

end ATK.WilsonTransferPositive

#print axioms ATK.WilsonTransferPositive.uniform_wilson_decay_iff_linear_defect

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance gapDifferenceMS : MeasurableSpace (SU N) := borel _
local instance gapDifferenceMu : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "CC" => Lp ℂ 2 (μ (d := d) (L := L) (N := N))

/-- Equivalent unnormalized spectral separation: the target needs only
the difference of the two actual operator norms, scaled by the vacuum
eigenvalue and lattice spacing. -/
theorem wilson_linear_defect_iff_unnormalized (a β c : ℝ) :
    c*a ≤ 1 - ‖excitedNormalized (d := d) (L := L) (N := N) β‖ ↔
    c*a*‖(CTlinear β : CC →L[ℂ] CC)‖ ≤
      ‖(CTlinear β : CC →L[ℂ] CC)‖ -
        ‖excitedTransfer (CTlinear β : CC →L[ℂ] CC) (CTlinear_isSymmetric β)‖ := by
  rw [excitedNormalized_norm_exact]
  let T : CC →L[ℂ] CC := CTlinear β
  let S := excitedTransfer T (CTlinear_isSymmetric β)
  have ht : 0 < ‖T‖ := norm_pos_iff.mpr (CTlinear_ne_zero β)
  change c*a ≤ 1-‖S‖/‖T‖ ↔ c*a*‖T‖ ≤ ‖T‖-‖S‖
  rw [show 1-‖S‖/‖T‖ = (‖T‖-‖S‖)/‖T‖ by field_simp]
  exact le_div_iff₀ ht

end ATK.WilsonTransferPositive
#print axioms ATK.WilsonTransferPositive.wilson_linear_defect_iff_unnormalized
