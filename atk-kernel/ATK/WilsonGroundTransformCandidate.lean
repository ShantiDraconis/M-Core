import ATK.WilsonTransferHilbertForm

/-!
Candidate delta; no kernel replay asserted here.
Strict finite Wilson kernel lower bound and quantitative interval contraction
for the ground-state transformed transfer. This is neither an existence proof
of the positive ground state, nor a uniform continuum gap.
-/
namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open ATK.WilsonTransferSlice
open MeasureTheory
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]

noncomputable local instance : MeasurableSpace (SU N) := borel _
local instance : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local instance : IsProbabilityMeasure (η (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold η
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "HH" => H (d := d) (L := L) (N := N)
local notation "mβ" => (fun β : ℝ => Real.exp (-(|β| * stepBound d L N)))
local notation "Mβ" => (fun β : ℝ => Real.exp (|β| * stepBound d L N))

theorem K_strict_lower (β : ℝ) (h : HH) (V W : XX) :
    mβ β ≤ K β h V W := by
  unfold K
  apply Real.exp_le_exp.mpr
  have habs : |β * stepAction suTrace (curry V) (curry W) h| ≤
      |β| * stepBound d L N := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (step_bound V W h) (abs_nonneg _)
  linarith only [le_abs_self (β * stepAction suTrace (curry V) (curry W) h), habs]

theorem Kbar_strict_lower (β : ℝ) (V W : XX) :
    mβ β ≤ Kbar β V W := by
  have hm : Measurable (fun h : HH => K β h V W) :=
    (K_joint_measurable β).comp (measurable_id.prodMk measurable_const)
  have hi : Integrable (fun h : HH => K β h V W) η := by
    refine Integrable.of_bound hm.aestronglyMeasurable (Mβ β) ?_
    exact ae_of_all _ fun h => by
      rw [Real.norm_eq_abs]
      exact K_bound β h V W
  unfold Kbar
  calc
    mβ β = ∫ _ : HH, mβ β ∂η := by simp
    _ ≤ _ := integral_mono_ae (integrable_const _) hi
      (ae_of_all _ fun h => K_strict_lower β h V W)

theorem finite_kernel_minorization_coeff (β : ℝ) (V W : XX) :
    0 < mβ β / Mβ β ∧ mβ β / Mβ β ≤ 1 := by
  refine ⟨div_pos (Real.exp_pos _) (Real.exp_pos _), ?_⟩
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  simp only [one_mul]
  exact (Kbar_strict_lower β V W).trans ((le_abs_self _).trans (Kbar_bound β V W))

theorem nonnegative_transfer_two_sided (β : ℝ) {f : XX → ℝ}
    (hf : Integrable f μ) (hn : ∀ W, 0 ≤ f W) (V : XX) :
    mβ β * (∫ W, f W ∂μ) ≤ transfer β f V ∧
      transfer β f V ≤ Mβ β * (∫ W, f W ∂μ) := by
  unfold transfer
  constructor
  · rw [← integral_const_mul]
    exact integral_mono_ae (hf.const_mul _) (kernel_times_integrable β V hf)
      (ae_of_all _ fun W => mul_le_mul_of_nonneg_right (Kbar_strict_lower β V W) (hn W))
  · rw [← integral_const_mul]
    exact integral_mono_ae (kernel_times_integrable β V hf) (hf.const_mul _)
      (ae_of_all _ fun W => mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (Kbar_bound β V W)) (hn W))

theorem transfer_sub_scaled (β c : ℝ) {f g : XX → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (V : XX) :
    transfer β (fun W => f W - c * g W) V =
      transfer β f V - c * transfer β g V := by
  unfold transfer
  have hi := kernel_times_integrable β V hf
  have hj := (kernel_times_integrable β V hg).const_mul c
  calc
    _ = ∫ W, (Kbar β V W * f W - c * (Kbar β V W * g W)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun W => by ring
    _ = _ := by rw [integral_sub hi hj, integral_const_mul]

/-- Pure scalar component of the exact interval-contraction argument. -/
theorem lower_normalized_interval (m M I A B l J : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hI : 0 < I) (hA : 0 < A)
    (hAM : A ≤ M * I) (hJ : 0 ≤ J - l * I)
    (hB : m * (J - l * I) ≤ B - l * A) :
    l + (m / M) * (J / I - l) ≤ B / A := by
  have hQ : 0 ≤ (m/M) * (J/I-l) := by
    apply mul_nonneg (div_nonneg hm.le hM.le)
    apply sub_nonneg.mpr
    exact (le_div_iff₀ hI).mpr (by linarith)
  have h := mul_le_mul_of_nonneg_left hAM hQ
  have hh : ((m/M) * (J/I-l)) * (M * I) = m * (J-l*I) := by
    field_simp [ne_of_gt hM, ne_of_gt hI] <;> ring
  rw [hh] at h
  apply (le_div_iff₀ hA).mpr
  calc
    (l + (m/M)*(J/I-l))*A = l*A + ((m/M)*(J/I-l))*A := by ring
    _ ≤ l*A + m*(J-l*I) := add_le_add_left h _
    _ ≤ B := by linarith

/-- For every pair ψ,φ with lφ≤ψ≤uφ, φ nonnegative of positive integral,
the exact averaged Wilson transfer contracts the interval after division by
Tφ. The common centre is J/I, independent of V. No eigenfunction is assumed. -/
theorem normalized_transfer_interval (β l u : ℝ) {φ ψ : XX → ℝ}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ)
    (hpos : ∀ W, 0 ≤ φ W)
    (hI : 0 < ∫ W, φ W ∂μ)
    (hl : ∀ W, l * φ W ≤ ψ W)
    (hu : ∀ W, ψ W ≤ u * φ W) (V : XX) :
    let ε := mβ β / Mβ β
    let c := (∫ W, ψ W ∂μ) / (∫ W, φ W ∂μ)
    l + ε * (c-l) ≤ transfer β ψ V / transfer β φ V ∧
      transfer β ψ V / transfer β φ V ≤ u - ε * (u-c) := by
  let I := ∫ W, φ W ∂μ
  let J := ∫ W, ψ W ∂μ
  let A := transfer β φ V
  let B := transfer β ψ V
  have hAA := nonnegative_transfer_two_sided β hφ hpos V
  have hA : 0 < A := (mul_pos (Real.exp_pos _) hI).trans_le hAA.1
  have hlow : Integrable (fun W => ψ W - l * φ W) μ := hψ.sub (hφ.const_mul l)
  have hhi : Integrable (fun W => u * φ W - ψ W) μ := (hφ.const_mul u).sub hψ
  have hlI : 0 ≤ J - l*I := by
    dsimp [J,I]
    rw [← integral_const_mul, ← integral_sub hψ (hφ.const_mul l)]
    exact integral_nonneg (fun W => sub_nonneg.mpr (hl W))
  have huI : 0 ≤ u*I-J := by
    dsimp [I,J]
    rw [← integral_const_mul, ← integral_sub (hφ.const_mul u) hψ]
    exact integral_nonneg (fun W => sub_nonneg.mpr (hu W))
  have hlT := (nonnegative_transfer_two_sided β hlow
    (fun W => sub_nonneg.mpr (hl W)) V).1
  rw [integral_sub hψ (hφ.const_mul l), integral_const_mul, transfer_sub_scaled β l hψ hφ V] at hlT
  have huT := (nonnegative_transfer_two_sided β hhi
    (fun W => sub_nonneg.mpr (hu W)) V).1
  have hs : transfer β (fun W => u*φ W - ψ W) V =
      u * A - B := by
    unfold A B transfer
    calc
      _ = ∫ W, (u * (Kbar β V W * φ W) - Kbar β V W * ψ W) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun W => by ring
      _ = _ := by rw [integral_sub ((kernel_times_integrable β V hφ).const_mul u)
        (kernel_times_integrable β V hψ), integral_const_mul]
  rw [integral_sub (hφ.const_mul u) hψ, integral_const_mul, hs] at huT
  change l + (mβ β/Mβ β)*(J/I-l) ≤ B/A ∧
      B/A ≤ u - (mβ β/Mβ β)*(u-J/I)
  constructor
  · exact lower_normalized_interval _ _ I A B l J (Real.exp_pos _) (Real.exp_pos _)
      hI hA hAA.2 hlI hlT
  · have h1 : 0 ≤ -J - (-u)*I := by linarith
    have h2 : mβ β * (-J - (-u)*I) ≤ -B - (-u)*A := by
      change mβ β * (u*I - J) ≤ u*A-B at huT
      calc
        _ = mβ β * (u*I-J) := by ring
        _ ≤ u*A-B := huT
        _ = _ := by ring
    have h3 := lower_normalized_interval (mβ β) (Mβ β) I A (-B) (-u) (-J)
      (Real.exp_pos _) (Real.exp_pos _) hI hA hAA.2 h1 h2
    rw [neg_div, neg_div] at h3
    linarith

/-- Difference of normalized outputs at two configurations. If φ is an
actual strictly positive eigenfunction, this applies to its ground-state
transform, not to row-normalization of a different transfer. -/
theorem normalized_transfer_pair_contraction (β l u : ℝ) {φ ψ : XX → ℝ}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ)
    (hpos : ∀ W, 0 ≤ φ W) (hI : 0 < ∫ W, φ W ∂μ)
    (hl : ∀ W, l*φ W ≤ ψ W) (hu : ∀ W, ψ W ≤ u*φ W) (V W : XX) :
    |transfer β ψ V / transfer β φ V - transfer β ψ W / transfer β φ W| ≤
      (1 - mβ β / Mβ β) * (u-l) := by
  have hV := normalized_transfer_interval β l u hφ hψ hpos hI hl hu V
  have hW := normalized_transfer_interval β l u hφ hψ hpos hI hl hu W
  dsimp only at hV hW
  apply abs_le.mpr
  constructor <;> linarith only [hV.1, hV.2, hW.1, hW.2]

/-- Concrete spectral consumer: whenever genuine pointwise eigenfunctions
of the same transfer are available, their ratio obeys the oscillation bound. -/
theorem eigenratio_pair_contraction (β l u λ r : ℝ) {φ ψ : XX → ℝ}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ)
    (hpos : ∀ W, 0 < φ W) (hI : 0 < ∫ W, φ W ∂μ)
    (hl : ∀ W, l*φ W ≤ ψ W) (hu : ∀ W, ψ W ≤ u*φ W)
    (hλ : 0 < λ)
    (hTφ : ∀ W, transfer β φ W = λ * φ W)
    (hTψ : ∀ W, transfer β ψ W = r * ψ W) (V W : XX) :
    (|r| / λ) * |ψ V / φ V - ψ W / φ W| ≤
      (1 - mβ β / Mβ β) * (u-l) := by
  have h := normalized_transfer_pair_contraction β l u hφ hψ
    (fun W => (hpos W).le) hI hl hu V W
  have hEq (Z : XX) :
      transfer β ψ Z / transfer β φ Z = (r/λ) * (ψ Z/φ Z) := by
    rw [hTψ Z, hTφ Z]
    field_simp [ne_of_gt hλ, ne_of_gt (hpos Z)] <;> ring
  rw [hEq V, hEq W, ← mul_sub, abs_mul, abs_div, abs_of_pos hλ] at h
  exact h

/-- Attained nonconstant eigenfunction-ratio extrema imply an explicit
finite spectral ratio bound. Extrema and eigenfunction existence remain
separate obligations for the original Wilson operator. -/
theorem eigenratio_gap_attained (β l u λ r : ℝ) {φ ψ : XX → ℝ}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ)
    (hpos : ∀ W, 0 < φ W) (hI : 0 < ∫ W, φ W ∂μ)
    (hl : ∀ W, l*φ W ≤ ψ W) (hu : ∀ W, ψ W ≤ u*φ W)
    (hλ : 0 < λ)
    (hTφ : ∀ W, transfer β φ W = λ * φ W)
    (hTψ : ∀ W, transfer β ψ W = r * ψ W)
    (hlu : l < u) (V W : XX)
    (huatt : ψ V = u * φ V) (hlatt : ψ W = l * φ W) :
    |r| / λ ≤ 1 - mβ β / Mβ β := by
  have h := eigenratio_pair_contraction β l u λ r hφ hψ hpos hI
    hl hu hλ hTφ hTψ V W
  have hv : ψ V / φ V = u := (div_eq_iff (ne_of_gt (hpos V))).mpr huatt
  have hw : ψ W / φ W = l := (div_eq_iff (ne_of_gt (hpos W))).mpr hlatt
  rw [hv, hw, abs_of_pos (sub_pos.mpr hlu)] at h
  exact (mul_le_mul_right₀ (sub_pos.mpr hlu)).mp h

/-- Positive symmetric two-state Markov operator. Same elementary arithmetic
as the genuine transfer's conditional spectral contraction, but only a
counterexample to uniformity from positivity/symmetry alone. -/
def twoState (a x y : ℝ) : ℝ × ℝ := ((1-a)*x+a*y, a*x+(1-a)*y)

theorem twoState_constant (a : ℝ) : twoState a 1 1 = (1,1) := by
  unfold twoState
  congr 1 <;> ring

theorem twoState_odd (a : ℝ) : twoState a 1 (-1) = (1-2*a, -(1-2*a)) := by
  unfold twoState
  congr 1 <;> ring

theorem arbitrarily_small_twoState_gap (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ 0 < 2*a ∧ 2*a < δ ∧
      twoState a 1 1 = (1,1) ∧
      twoState a 1 (-1) = (1-2*a, -(1-2*a)) := by
  let a := min (δ/4) (1/4)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have h1 : a ≤ δ/4 := min_le_left _ _
  have h2 : a ≤ 1/4 := min_le_right _ _
  exact ⟨a, ha, by linarith, by linarith, by linarith,
    twoState_constant a, twoState_odd a⟩

#check Tlinear_form
#check Tlinear_physical_nonneg
#print axioms K_strict_lower
#print axioms Kbar_strict_lower
#print axioms finite_kernel_minorization_coeff
#print axioms nonnegative_transfer_two_sided
#print axioms transfer_sub_scaled
#print axioms lower_normalized_interval
#print axioms normalized_transfer_interval
#print axioms normalized_transfer_pair_contraction
#print axioms eigenratio_pair_contraction
#print axioms eigenratio_gap_attained
#print axioms twoState_constant
#print axioms twoState_odd
#print axioms arbitrarily_small_twoState_gap
end ATK.WilsonTransferPositive
