import ATK.WilsonTransferPositive

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open ATK.WilsonTransferSlice ATK.WilsonSiteReflection
open MeasureTheory MeasureTheory.Measure Finset
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]

noncomputable local instance : MeasurableSpace (SU N) := borel _
local instance : BorelSpace (SU N) := ⟨rfl⟩
local instance : ContinuousInv (SU N) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val
local instance matrixSecondCountableK : SecondCountableTopology (Matrix N N ℂ) :=
  inferInstanceAs (SecondCountableTopology (N → N → ℂ))
local instance suSecondCountableK : SecondCountableTopology (SU N) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance : MeasurableMul₂ (SU N) := ⟨continuous_mul.measurable⟩
local instance : MeasurableInv (SU N) := ⟨continuous_inv.measurable⟩

local instance : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance

local instance : IsProbabilityMeasure (η (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold η
  infer_instance

noncomputable def Kbar (β : ℝ) (V W : X (d := d) (L := L) (N := N)) : ℝ :=
  ∫ h, K β h V W ∂η

theorem K_one_symmetric (β : ℝ) (V W : X (d := d) (L := L) (N := N)) :
    K β (fun _ => 1) V W = K β (fun _ => 1) W V := by
  unfold K
  rw [step_identity, step_identity]
  have he (p : Sitio d L × Fin d) : suTrace (V p * (W p)⁻¹) =
      suTrace (W p * (V p)⁻¹) := by
    rw [← suTrace_inverse (V p * (W p)⁻¹), mul_inv_rev, inv_inv]
  simp_rw [he]
  ring_nf

theorem K_reverse (β : ℝ) (h : H (d := d) (L := L) (N := N))
    (V W : X (d := d) (L := L) (N := N)) :
    K β h V W = K β (fun x => (h x)⁻¹) W V := by
  unfold K
  unfold stepAction
  have he (x : Sitio d L) (j : Fin d) :
      suTrace (acao h (curry W) x j * (curry V x j)⁻¹) =
      suTrace (acao (fun x => (h x)⁻¹) (curry V) x j * (curry W x j)⁻¹) := by
    rw [← suTrace_inverse (acao h (curry W) x j * (curry V x j)⁻¹)]
    have hconj := suTrace_class (h x) (acao (fun x => (h x)⁻¹) (curry V) x j * (curry W x j)⁻¹)
    rw [← hconj]
    congr 1
    simp only [acao, mul_inv_rev, inv_inv]
    group
  unfold mixedAction
  simp_rw [he]
  ring_nf

theorem eta_inv_preserves :
    MeasurePreserving (MeasurableEquiv.inv (H (d := d) (L := L) (N := N))) η η := by
  letI := suHaar_probability (N := N)
  letI := ATK.WilsonSiteMeasure.suHaar_inversion (N := N)
  exact measurePreserving_pi (fun _ : Sitio d L => suHaar) (fun _ => suHaar)
    (fun _ => measurePreserving_inv suHaar)

theorem Kbar_symmetric (β : ℝ) (V W : X (d := d) (L := L) (N := N)) :
    Kbar β V W = Kbar β W V := by
  unfold Kbar
  simp_rw [K_reverse β _ V W]
  exact eta_inv_preserves.integral_comp' (fun h => K β h W V)

theorem Kbar_nonneg (β : ℝ) (V W : X (d := d) (L := L) (N := N)) :
    0 ≤ Kbar β V W :=
  integral_nonneg (fun _ => Real.exp_nonneg _)

theorem K_joint_measurable (β : ℝ) :
    Measurable (fun p : H (d := d) (L := L) (N := N) ×
        (X (d := d) (L := L) (N := N) × X (d := d) (L := L) (N := N)) =>
      K β p.1 p.2.1 p.2.2) := by
  have hm (x : Sitio d L) (j : Fin d) : Measurable (fun p : H (d := d) (L := L) (N := N) × (X (d := d) (L := L) (N := N) × X (d := d) (L := L) (N := N)) =>
      suTrace (acao p.1 (curry p.2.2) x j * (curry p.2.1 x j)⁻¹)) := by
    unfold acao curry
    exact suTrace_measurable.comp ((((measurable_pi_apply x).comp measurable_fst).mul
      ((measurable_pi_apply (x,j)).comp (measurable_snd.comp measurable_snd))).mul
        (((measurable_pi_apply (x+e j)).comp measurable_fst).inv) |>.mul
          (((measurable_pi_apply (x,j)).comp (measurable_fst.comp measurable_snd)).inv))
  have hmixed : Measurable (fun p : H (d := d) (L := L) (N := N) × (X (d := d) (L := L) (N := N) × X (d := d) (L := L) (N := N)) => mixedAction suTrace (curry p.2.1) (curry p.2.2) p.1) :=
    Finset.measurable_sum _ (fun x _ => Finset.measurable_sum _ (fun j _ => measurable_const.sub (hm x j)))
  have hV := spatialAction_measurable (d := d) (L := L) (N := N)
  have hs : Measurable (fun p : H (d := d) (L := L) (N := N) × (X (d := d) (L := L) (N := N) × X (d := d) (L := L) (N := N)) =>
      stepAction suTrace (curry p.2.1) (curry p.2.2) p.1) :=
    (measurable_const.add (measurable_const.mul hmixed)).add
      (((hV.comp (measurable_fst.comp measurable_snd)).add
         (hV.comp (measurable_snd.comp measurable_snd))).div_const _)
  exact Real.measurable_exp.comp (measurable_const.mul hs)

noncomputable def stepBound (d L : ℕ) [NeZero L] (N : Type*) [Fintype N] : ℝ :=
    (Fintype.card (Sitio d L) : ℝ) * (1 + Fintype.card N) +
      2 * (Fintype.card (Sitio d L) : ℝ) * (Fintype.card (Fin d) : ℝ) *
        (1+Fintype.card N) + ATK.BoundedWilsonLaw.actionBound d L (Fintype.card N)

theorem abs_mixedAction (V W : X (d := d) (L := L) (N := N)) (h : H (d := d) (L := L) (N := N)) :
    |mixedAction suTrace (curry V) (curry W) h| ≤
      (Fintype.card (Sitio d L) : ℝ) * Fintype.card (Fin d) * (1+Fintype.card N) := by
  unfold mixedAction
  calc
    |∑ x : Sitio d L, ∑ j : Fin d, (1 - suTrace (acao h (curry W) x j * (curry V x j)⁻¹))|
       ≤ ∑ x : Sitio d L, |∑ j : Fin d, (1 - suTrace (acao h (curry W) x j * (curry V x j)⁻¹))| :=
         abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Sitio d L, ∑ j : Fin d, |1 - suTrace (acao h (curry W) x j * (curry V x j)⁻¹)| :=
      sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _ : Sitio d L, ∑ _ : Fin d, (1 + (Fintype.card N : ℝ)) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro j _
      exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (suTrace_abs (N := N) _) _)
    _ = _ := by simp [mul_assoc]; ring

theorem step_bound (V W : X (d := d) (L := L) (N := N)) (h : H (d := d) (L := L) (N := N)) :
    |stepAction suTrace (curry V) (curry W) h| ≤ stepBound d L N := by
  unfold stepAction stepBound
  have h1 : |(1 : ℝ) - suTrace (1 : SU N)| ≤ 1 + Fintype.card N := by
    exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (suTrace_abs (N := N) _) _)
  have h2 := abs_mixedAction V W h
  have h3 : |(wilson suTrace (curry V) + wilson suTrace (curry W))/2| ≤
      ATK.BoundedWilsonLaw.actionBound d L (Fintype.card N) := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h := (abs_add_le _ _).trans (add_le_add (spatialAction_bound V) (spatialAction_bound W))
    unfold spatialAction at h
    linarith
  have h4 := abs_add_le ((Fintype.card (Sitio d L) : ℝ) * (1-suTrace (1 : SU N)) +
    2 * mixedAction suTrace (curry V) (curry W) h)
    ((wilson suTrace (curry V) + wilson suTrace (curry W))/2)
  have h5 := abs_add_le ((Fintype.card (Sitio d L) : ℝ) * (1-suTrace (1 : SU N)))
    (2 * mixedAction suTrace (curry V) (curry W) h)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card (Sitio d L) : ℝ)),
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h5
  have h6 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (Fintype.card (Sitio d L) : ℝ))
  linarith

theorem K_bound (β : ℝ) (h : H (d := d) (L := L) (N := N)) (V W : X (d := d) (L := L) (N := N)) :
    |K β h V W| ≤ Real.exp (|β| * stepBound d L N) := by
  unfold K
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    -β * stepAction suTrace (curry V) (curry W) h ≤
      |-β * stepAction suTrace (curry V) (curry W) h| := le_abs_self _
    _ ≤ _ := by rw [abs_mul, abs_neg]; gcongr; exact step_bound V W h

#print axioms K_one_symmetric
#print axioms K_reverse
#print axioms eta_inv_preserves
#print axioms Kbar_symmetric
#print axioms Kbar_nonneg
#print axioms K_joint_measurable
#print axioms abs_mixedAction
#print axioms step_bound
#print axioms K_bound
end ATK.WilsonTransferPositive
