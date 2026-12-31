import ATK.WilsonTransferStrictPositive

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open ATK.WilsonTransferSlice
open MeasureTheory Finset
set_option maxHeartbeats 1200000
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]

noncomputable local instance kernelContMS : MeasurableSpace (SU N) := borel _
local instance kernelContBorel : BorelSpace (SU N) := ⟨rfl⟩
local instance kernelContInv : ContinuousInv (SU N) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val
local instance kernelContMatrixSC : SecondCountableTopology (Matrix N N ℂ) :=
  inferInstanceAs (SecondCountableTopology (N → N → ℂ))
local instance kernelContSC : SecondCountableTopology (SU N) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance kernelContT2 : T2Space (SU N) := Topology.IsEmbedding.subtypeVal.t2Space
local instance kernelContCompact : CompactSpace (SU N) := isCompact_iff_compactSpace.mp compact_su
local instance kernelContEta : IsProbabilityMeasure (η (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold η
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "HH" => H (d := d) (L := L) (N := N)

theorem suTrace_continuous : Continuous (suTrace (N := N)) :=
  Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)

theorem spatialAction_continuous : Continuous (spatialAction (d := d) (L := L) (N := N)) := by
  unfold spatialAction wilson plaqueta curry
  apply continuous_finset_sum
  intro x hx
  apply continuous_finset_sum
  intro i hi
  apply continuous_finset_sum
  intro j hj
  apply continuous_const.sub
  apply suTrace_continuous.comp
  fun_prop

theorem K_joint_continuous (β : ℝ) :
    Continuous (fun p : HH × (XX × XX) => K β p.1 p.2.1 p.2.2) := by
  have hm (x : Sitio d L) (j : Fin d) :
      Continuous (fun p : HH × (XX × XX) =>
      suTrace (acao p.1 (curry p.2.2) x j * (curry p.2.1 x j)⁻¹)) := by
    apply suTrace_continuous.comp
    unfold acao curry
    fun_prop
  have hmixed : Continuous (fun p : HH × (XX × XX) => mixedAction suTrace (curry p.2.1) (curry p.2.2) p.1) :=
    continuous_finset_sum _ (fun x _ => continuous_finset_sum _ (fun j _ => continuous_const.sub (hm x j)))
  have hV := spatialAction_continuous (d := d) (L := L) (N := N)
  have hs : Continuous (fun p : HH × (XX × XX) =>
      stepAction suTrace (curry p.2.1) (curry p.2.2) p.1) :=
    (continuous_const.add (continuous_const.mul hmixed)).add
      (((hV.comp (continuous_fst.comp continuous_snd)).add
        (hV.comp (continuous_snd.comp continuous_snd))).div_const _)
  exact Real.continuous_exp.comp (continuous_const.mul hs)

theorem integrate_compact_continuous {A B : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    [LocallyCompactSpace A] [TopologicalSpace B] [CompactSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [OpensMeasurableSpace B] {m : Measure B} [IsProbabilityMeasure m]
    {f : B × A → ℝ} (hf : Continuous f) : Continuous (fun a => ∫ b, f (b,a) ∂m) := by
  have hc := continuous_parametric_integral_of_continuous (μ := m)
    (f := fun a b => f (b,a)) (hf.comp continuous_swap) isCompact_univ
  simpa using hc

theorem Kbar_continuous (β : ℝ) : Continuous (fun z : XX × XX => Kbar β z.1 z.2) := by
  exact integrate_compact_continuous (A := XX × XX) (B := HH) (m := η)
    (K_joint_continuous (d := d) (L := L) (N := N) β)

#print axioms suTrace_continuous
#print axioms spatialAction_continuous
#print axioms K_joint_continuous
#print axioms Kbar_continuous
end ATK.WilsonTransferPositive
