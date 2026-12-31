import ATK.WilsonTransferAveraged

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open ATK.WilsonTransferSlice
open MeasureTheory MeasureTheory.Measure Finset
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]

noncomputable local instance gaugeMS : MeasurableSpace (SU N) := borel _
local instance gaugeBorel : BorelSpace (SU N) := ⟨rfl⟩
local instance gaugeInv : ContinuousInv (SU N) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val
local instance matrixSecondCountableG : SecondCountableTopology (Matrix N N ℂ) :=
  inferInstanceAs (SecondCountableTopology (N → N → ℂ))
local instance suSecondCountableG : SecondCountableTopology (SU N) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance gaugeMulM : MeasurableMul₂ (SU N) := ⟨continuous_mul.measurable⟩
local instance gaugeInvM : MeasurableInv (SU N) := ⟨continuous_inv.measurable⟩

local instance gaugeMuProb : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local instance gaugeEtaProb : IsProbabilityMeasure (η (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold η
  infer_instance

local notation "XX" => X (d := d) (L := L) (N := N)
local notation "HH" => H (d := d) (L := L) (N := N)

theorem acaoP_comp (a b : HH) (V : XX) :
    acaoP a (acaoP b V) = acaoP (a*b) V := by
  funext p
  simp only [acaoP, Pi.mul_apply, mul_inv_rev]
  group

theorem eta_right_preserves (b : HH) :
    MeasurePreserving (MeasurableEquiv.mulRight b) η η := by
  letI := suHaar_probability (N := N)
  letI := suHaar_right (N := N)
  exact measurePreserving_pi (fun _ : Sitio d L => suHaar) (fun _ => suHaar)
    (fun x => measurePreserving_mul_right suHaar (b x))

theorem K_right_covariant (β : ℝ) (h b : HH) (V W : XX) :
    K β h V (acaoP b W) = K β (h*b) V W := by
  rw [K_gauge, K_gauge β (h*b), acaoP_comp]

theorem Kbar_right_invariant (β : ℝ) (b : HH) (V W : XX) :
    Kbar β V (acaoP b W) = Kbar β V W := by
  unfold Kbar
  simp_rw [K_right_covariant]
  exact (eta_right_preserves b).integral_comp' (fun h => K β h V W)

theorem Kbar_left_invariant (β : ℝ) (b : HH) (V W : XX) :
    Kbar β (acaoP b V) W = Kbar β V W := by
  rw [Kbar_symmetric β (acaoP b V) W, Kbar_right_invariant, Kbar_symmetric β W V]

theorem transfer_invariant (β : ℝ) (f : XX → ℝ) (b : HH) (V : XX) :
    transfer β f (acaoP b V) = transfer β f V := by
  unfold transfer
  simp_rw [Kbar_left_invariant]

#print axioms acaoP_comp
#print axioms eta_right_preserves
#print axioms K_right_covariant
#print axioms Kbar_right_invariant
#print axioms Kbar_left_invariant
#print axioms transfer_invariant
end ATK.WilsonTransferPositive
