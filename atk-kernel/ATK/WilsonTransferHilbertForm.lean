import ATK.WilsonTransferHilbert

namespace ATK.WilsonTransferPositive
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
variable {d L : ℕ} [NeZero L] {N : Type*} [Fintype N] [DecidableEq N]
noncomputable local instance : MeasurableSpace (SU N) := borel _
local instance : IsProbabilityMeasure (μ (d := d) (L := L) (N := N)) := by
  letI := suHaar_probability (N := N)
  unfold μ
  infer_instance
local notation "XX" => X (d := d) (L := L) (N := N)
local notation "LL" => Lp ℝ 2 (μ (d := d) (L := L) (N := N))

theorem bilinear_integrable (β : ℝ) (f g : LL) :
    Integrable (fun z : XX × XX => f z.1 * g z.2 * Kbar β z.1 z.2) (μ.prod μ) := by
  have hi : Integrable (fun z : XX × XX => f z.1 * g z.2) (μ.prod μ) :=
    (L2_integrable f).mul_prod (L2_integrable g)
  exact hi.mul_bdd (Kbar_measurable β).aestronglyMeasurable
    (ae_of_all _ fun z => Kbar_bound β z.1 z.2)

theorem Tlinear_form (β : ℝ) (f g : LL) :
    inner ℝ f (Tlinear β g) = ∫ z : XX × XX, f z.1 * g z.2 * Kbar β z.1 z.2 ∂(μ.prod μ) := by
  change inner ℝ f (Tlp β g) = _
  rw [MeasureTheory.L2.inner_def]
  rw [integral_prod _ (bilinear_integrable β f g)]
  apply integral_congr_ae
  filter_upwards [Tlp_ae β g] with V h
  rw [Real.inner_apply, h]
  unfold transfer
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun W => by ring

theorem Tlinear_symmetric (β : ℝ) (f g : LL) :
    inner ℝ f (Tlinear β g) = inner ℝ (Tlinear β f) g := by
  rw [real_inner_comm g (Tlinear β f), Tlinear_form, Tlinear_form]
  rw [← integral_prod_swap]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    change f z.2 * g z.1 * Kbar β z.2 z.1 = _
    rw [Kbar_symmetric β z.2 z.1]
    ring

theorem Tlinear_physical_nonneg {β : ℝ} (hb : 0 ≤ β) (f : LL)
    (hinv : ∀ g V, f (acaoP g V) = f V) :
    0 ≤ inner ℝ f (Tlinear β f) := by
  rw [Tlinear_form]
  exact L1_form_nonneg hb (Lp.stronglyMeasurable f).measurable (L2_integrable f) hinv

#print axioms bilinear_integrable
#print axioms Tlinear_form
#print axioms Tlinear_symmetric
#print axioms Tlinear_physical_nonneg
end ATK.WilsonTransferPositive
