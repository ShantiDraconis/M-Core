import ATK.WilsonTransferGauge
import ATK.WilsonTransferHilbertForm

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory MeasureTheory.Measure
set_option maxHeartbeats 1200000

section Generic
theorem measurable_section {A : Type*} [MeasurableSpace A] {k : A × A → ℝ}
    (hk : Measurable k) (v : A) : Measurable (fun w => k (v,w)) :=
  hk.comp (measurable_const.prodMk measurable_id)
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {m : Measure A} {n : Measure B} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
variable {act : B → A → A}
variable (hm : Measurable (fun p : B × A => act p.1 p.2))
variable (hp : ∀ b, MeasurePreserving (act b) m m)

include hm hp in
theorem action_pull_integrable {f : A → ℝ} (hf : Measurable f) (hi : Integrable f m) :
    Integrable (fun p : B × A => f (act p.1 p.2)) (n.prod m) := by
  apply (integrable_prod_iff (hf.comp hm).aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun b => (hp b).integrable_comp_of_integrable hi
  · have he : (fun b => ∫ x, ‖f (act b x)‖ ∂m) = fun _ : B => ∫ x, ‖f x‖ ∂m := by
      funext b
      have h := integral_map (μ := m) (hp b).measurable.aemeasurable hf.norm.aestronglyMeasurable
      rw [(hp b).map_eq] at h
      exact h.symm
    change Integrable (fun b => ∫ x, ‖f (act b x)‖ ∂m) n
    rw [he]
    exact integrable_const _

include hm hp in
theorem action_mean_integrable {f : A → ℝ} (hf : Measurable f) (hi : Integrable f m) :
    Integrable (fun x => ∫ b, f (act b x) ∂n) m :=
  (action_pull_integrable hm hp hf hi).integral_prod_right

include hm hp in
theorem action_mean_pairing {f g : A → ℝ} (hf : Measurable f) (hi : Integrable f m)
    (hg : Measurable g) {C : ℝ} (hgB : ∀ x, |g x| ≤ C)
    (hgI : ∀ b x, g (act b x) = g x) :
    (∫ x, g x * (∫ b, f (act b x) ∂n) ∂m) = ∫ x, g x * f x ∂m := by
  let F : B × A → ℝ := fun p => g p.2 * f (act p.1 p.2)
  have hF : Integrable F (n.prod m) := by
    have h := (action_pull_integrable (n := n) hm hp hf hi).mul_bdd
      (hg.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p : B × A => hgB p.2)
    convert h using 1
    funext p
    dsimp [F]
    ring
  have h1 : (fun x => g x * (∫ b, f (act b x) ∂n)) = fun x => ∫ b, F (b,x) ∂n := by
    funext x
    exact (integral_const_mul _ _).symm
  rw [h1, ← integral_prod_symm F hF, integral_prod F hF]
  have h2 : (fun b => ∫ x, F (b,x) ∂m) = fun _ : B => ∫ x, g x * f x ∂m := by
    funext b
    have he : (fun x => F (b,x)) = fun x => (g * f) (act b x) := by
      funext x
      dsimp [F]
      rw [hgI b x]
    rw [he]
    have h := integral_map (μ := m) (hp b).measurable.aemeasurable ((hg.mul hf).aestronglyMeasurable)
    rw [(hp b).map_eq] at h
    exact h.symm
  rw [h2]
  simp
end Generic

variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance meanMS : MeasurableSpace (SU N) := borel _
local instance meanBorel : BorelSpace (SU N) := ⟨rfl⟩
local instance meanInv : ContinuousInv (SU N) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val
local instance matrixSecondCountableM : SecondCountableTopology (Matrix N N ℂ) :=
  inferInstanceAs (SecondCountableTopology (N → N → ℂ))
local instance suSecondCountableM : SecondCountableTopology (SU N) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance meanMulM : MeasurableMul₂ (SU N) := ⟨continuous_mul.measurable⟩
local instance meanInvM : MeasurableInv (SU N) := ⟨continuous_inv.measurable⟩
local instance meanMuProb : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local instance meanEtaProb : IsProbabilityMeasure (η (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold η
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "HH" => H (d := d) (L := L) (N := N)
local notation "LL" => Lp ℝ 2 (μ (d := d) (L := L) (N := N))

theorem action_joint_measurable :
    Measurable (fun p : HH × XX => acaoP p.1 p.2) := by
  apply measurable_pi_lambda
  intro p
  unfold acaoP
  exact (((measurable_pi_apply p.1).comp measurable_fst).mul
    ((measurable_pi_apply p).comp measurable_snd)).mul
      (((measurable_pi_apply (p.1+e p.2)).comp measurable_fst).inv)

noncomputable def gaugeMean (f : XX → ℝ) (V : XX) : ℝ :=
  ∫ h : HH, f (acaoP h V) ∂η

theorem gaugeMean_invariant (f : XX → ℝ) (b : HH) (V : XX) :
    gaugeMean f (acaoP b V) = gaugeMean f V := by
  unfold gaugeMean
  simp_rw [acaoP_comp]
  exact (eta_right_preserves b).integral_comp' (fun h => f (acaoP h V))

theorem gaugeMean_measurable {f : XX → ℝ} (hf : Measurable f) :
    Measurable (gaugeMean f) :=
  (hf.comp action_joint_measurable).stronglyMeasurable.integral_prod_left'.measurable

theorem gaugeMean_integrable {f : XX → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (gaugeMean f) μ :=
  action_mean_integrable (n := η) action_joint_measurable gauge_preserves hf hi

theorem transfer_mean_eq {f : XX → ℝ} (hf : Measurable f) (hi : Integrable f μ)
    (β : ℝ) (V : XX) :
    transfer β (gaugeMean f) V = transfer β f V := by
  unfold transfer gaugeMean
  have hsect : Measurable (fun W : XX => Kbar β V W) :=
    measurable_section (A := XX) (Kbar_measurable (d := d) (L := L) (N := N) β) V
  exact action_mean_pairing (m := μ) (n := η) (act := acaoP) action_joint_measurable gauge_preserves hf hi
    hsect
    (Kbar_bound β V) (fun b W => Kbar_right_invariant β b V W)

theorem transfer_quadratic_mean_eq {f : XX → ℝ} (hf : Measurable f) (hi : Integrable f μ)
    (β : ℝ) :
    (∫ V, f V * transfer β f V ∂μ) =
      ∫ V, gaugeMean f V * transfer β (gaugeMean f) V ∂μ := by
  have h := action_mean_pairing (n := η) action_joint_measurable gauge_preserves hf hi
    (transfer_measurable β hf) (transfer_bound β hi) (transfer_invariant β f)
  simp_rw [transfer_mean_eq hf hi β]
  change (∫ V, transfer β f V * gaugeMean f V ∂μ) = _ at h
  simpa only [mul_comm] using h.symm

#print axioms action_pull_integrable
#print axioms action_mean_integrable
#print axioms action_mean_pairing
#print axioms action_joint_measurable
#print axioms gaugeMean_invariant
#print axioms gaugeMean_measurable
#print axioms gaugeMean_integrable
#print axioms transfer_mean_eq
#print axioms transfer_quadratic_mean_eq
end ATK.WilsonTransferPositive
