import ATK.WilsonTransferSlice
import ATK.WilsonSiteMeasure

/-!
The genuine one-step Wilson action on spatial link configurations.  The
temporal link field acts on the upper slice as an actual gauge transformation.
For nonnegative coupling, the transfer quadratic form on bounded measurable
gauge-invariant tests is nonnegative, with every temporal link field and hence
with its normalized Haar average. This is a finite lattice quadratic-form
result, not a continuum construction or a statement about a spectral gap.
-/
namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open ATK.WilsonTransferSlice ATK.WilsonIntegralKernel
open MeasureTheory Finset
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]

noncomputable local instance : MeasurableSpace (SU N) := borel _
local instance : BorelSpace (SU N) := ⟨rfl⟩
local instance : ContinuousInv (SU N) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val
local instance matrixSecondCountable : SecondCountableTopology (Matrix N N ℂ) :=
  inferInstanceAs (SecondCountableTopology (N → N → ℂ))
local instance suSecondCountable : SecondCountableTopology (SU N) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance : MeasurableMul₂ (SU N) := ⟨continuous_mul.measurable⟩
local instance : MeasurableInv (SU N) := ⟨continuous_inv.measurable⟩

abbrev X := ElosP d L (SU N)
abbrev H := Calibre d L (SU N)
noncomputable def μ : Measure (X (d := d) (L := L) (N := N)) := Measure.pi (fun _ => suHaar)
noncomputable def η : Measure (H (d := d) (L := L) (N := N)) := Measure.pi (fun _ => suHaar)

local instance : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance

local instance : IsProbabilityMeasure (η (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold η
  infer_instance

noncomputable def spatialAction (V : X (d := d) (L := L) (N := N)) : ℝ :=
  wilson suTrace (curry V)

noncomputable def temporalConstant (d L : ℕ) [NeZero L] (N : Type*) [Fintype N] [DecidableEq N] : ℝ :=
    Fintype.card (Sitio d L) * (1 - suTrace (1 : SU N)) +
      2 * Fintype.card (Sitio d L × Fin d)

theorem step_identity (V W : X (d := d) (L := L) (N := N)) :
    stepAction suTrace (curry V) (curry W) (fun _ => 1) =
      temporalConstant d L N + (spatialAction V + spatialAction W)/2 -
        2 * ∑ p : Sitio d L × Fin d, suTrace (V p * (W p)⁻¹) := by
  unfold stepAction temporalConstant spatialAction
  rw [mixed_action_one, Fintype.sum_prod_type]
  have h (x : Sitio d L) (j : Fin d) : suTrace (curry W x j * (curry V x j)⁻¹) =
      suTrace (V (x,j) * (W (x,j))⁻¹) := by
    rw [← ATK.WilsonSiteReflection.suTrace_inverse (curry W x j * (curry V x j)⁻¹)]
    simp [curry, mul_inv_rev]
  simp only [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_mul,
    Fintype.card_prod, Nat.cast_mul]
  ring

noncomputable def K (β : ℝ) (h : H (d := d) (L := L) (N := N))
    (V W : X (d := d) (L := L) (N := N)) : ℝ :=
  Real.exp (-β * stepAction suTrace (curry V) (curry W) h)

theorem K_gauge (β : ℝ) (h : H (d := d) (L := L) (N := N))
    (V W : X (d := d) (L := L) (N := N)) :
    K β h V W = K β (fun _ => 1) V (acaoP h W) := by
  unfold K
  rw [step_gauge_reduce suTrace_class, curry_acaoP]

theorem spatialAction_measurable :
    Measurable (spatialAction (d := d) (L := L) (N := N)) :=
  ATK.WilsonMeasurableProducer.measurable_wilson suTrace_measurable

theorem spatialAction_bound (V : X (d := d) (L := L) (N := N)) :
    |spatialAction V| ≤ ATK.BoundedWilsonLaw.actionBound d L (Fintype.card N) :=
  ATK.BoundedWilsonLaw.abs_wilson_le suTrace _ suTrace_abs V

theorem identity_form_nonneg {β : ℝ} (hb : 0 ≤ β)
    {f : X (d := d) (L := L) (N := N) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ x, |f x| ≤ C) :
    0 ≤ ∫ z, f z.1 * f z.2 * K β (fun _ => 1) z.1 z.2 ∂(μ.prod μ) := by
  let A : X (d := d) (L := L) (N := N) → ℝ := fun V => β/2 * spatialAction V
  let D := β/2 * ATK.BoundedWilsonLaw.actionBound d L (Fintype.card N)
  have hAm : Measurable A := measurable_const.mul spatialAction_measurable
  have hAb (V) : |A V| ≤ D := by
    dsimp [A,D]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β/2)]
    exact mul_le_mul_of_nonneg_left (spatialAction_bound V) (by positivity)
  have h := factorized_reflection_form (N := N) μ
    (fun p (V : X (d := d) (L := L) (N := N)) => V p)
    (fun p => measurable_pi_apply p) (fun _ => 2*β) (fun _ => by positivity)
    hAm hf hAb hfb hC
  have he : (fun z : X × X => f z.1 * f z.2 * K β (fun _ => 1) z.1 z.2) =
      fun z => Real.exp (-β * temporalConstant d L N) *
        (f z.1 * f z.2 * Real.exp (-A z.1 - A z.2 +
          ∑ p : Sitio d L × Fin d, (2*β) * suTrace (z.1 p * (z.2 p)⁻¹))) := by
    funext z
    unfold K
    rw [step_identity]
    have harg : -β * (temporalConstant d L N + (spatialAction z.1 + spatialAction z.2)/2 -
        2 * ∑ p : Sitio d L × Fin d, suTrace (z.1 p * (z.2 p)⁻¹)) =
        -β * temporalConstant d L N + (-A z.1 - A z.2 +
          ∑ p : Sitio d L × Fin d, (2*β) * suTrace (z.1 p * (z.2 p)⁻¹)) := by
      dsimp [A]
      rw [← mul_sum]
      ring
    rw [harg, Real.exp_add]
    ring
  rw [he, integral_const_mul]
  exact mul_nonneg (Real.exp_nonneg _) h

theorem gauge_preserves (h : H (d := d) (L := L) (N := N)) :
    MeasurePreserving (acaoP h) μ μ := by
  letI := suHaar_probability (N := N)
  letI := suHaar_left (N := N)
  letI := suHaar_right (N := N)
  exact acao_preserva suHaar h

noncomputable def gaugeEquiv (h : H (d := d) (L := L) (N := N)) : X (d := d) (L := L) (N := N) ≃ᵐ X (d := d) (L := L) (N := N) where
  toFun := acaoP h
  invFun := acaoP (fun x => (h x)⁻¹)
  left_inv := by
    intro V
    funext p
    simp only [acaoP, inv_inv]
    group
  right_inv := by
    intro V
    funext p
    simp only [acaoP, inv_inv]
    group
  measurable_toFun := (gauge_preserves h).measurable
  measurable_invFun := (gauge_preserves (fun x => (h x)⁻¹)).measurable

theorem gauge_form_eq (β : ℝ) (h : H (d := d) (L := L) (N := N))
    (f : X (d := d) (L := L) (N := N) → ℝ)
    (hinv : ∀ g V, f (acaoP g V) = f V) :
    (∫ z, f z.1 * f z.2 * K β h z.1 z.2 ∂(μ.prod μ)) =
      ∫ z, f z.1 * f z.2 * K β (fun _ => 1) z.1 z.2 ∂(μ.prod μ) := by
  let E : X (d := d) (L := L) (N := N) × X (d := d) (L := L) (N := N) ≃ᵐ X (d := d) (L := L) (N := N) × X (d := d) (L := L) (N := N) := (MeasurableEquiv.refl _).prodCongr (gaugeEquiv h)
  have hE : MeasurePreserving E (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod (gauge_preserves h)
  have heq : (fun z : X × X => f z.1 * f z.2 * K β h z.1 z.2) =
      fun z => f (E z).1 * f (E z).2 * K β (fun _ => 1) (E z).1 (E z).2 := by
    funext z
    change _ = f z.1 * f (acaoP h z.2) * K β (fun _ => 1) z.1 (acaoP h z.2)
    rw [hinv, K_gauge]
  rw [heq]
  exact hE.integral_comp' (fun z : X × X => f z.1 * f z.2 * K β (fun _ => 1) z.1 z.2)

theorem gauge_form_nonneg {β : ℝ} (hb : 0 ≤ β)
    {f : X (d := d) (L := L) (N := N) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ x, |f x| ≤ C)
    (hinv : ∀ g V, f (acaoP g V) = f V) (h : H (d := d) (L := L) (N := N)) :
    0 ≤ ∫ z, f z.1 * f z.2 * K β h z.1 z.2 ∂(μ.prod μ) := by
  rw [gauge_form_eq β h f hinv]
  exact identity_form_nonneg hb hf hC hfb

theorem temporal_averaged_form_nonneg {β : ℝ} (hb : 0 ≤ β)
    {f : X (d := d) (L := L) (N := N) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ x, |f x| ≤ C)
    (hinv : ∀ g V, f (acaoP g V) = f V) :
    0 ≤ ∫ h, (∫ z, f z.1 * f z.2 * K β h z.1 z.2 ∂(μ.prod μ)) ∂η := by
  apply integral_nonneg
  exact gauge_form_nonneg hb hf hC hfb hinv

#print axioms step_identity
#print axioms K_gauge
#print axioms spatialAction_measurable
#print axioms spatialAction_bound
#print axioms identity_form_nonneg
#print axioms gauge_preserves
#print axioms gauge_form_eq
#print axioms gauge_form_nonneg
#print axioms temporal_averaged_form_nonneg
end ATK.WilsonTransferPositive
