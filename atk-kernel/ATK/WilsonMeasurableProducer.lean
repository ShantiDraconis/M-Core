import ATK.BaseWilsonMedida
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory
open scoped ENNReal
namespace ATK.WilsonMeasurableProducer
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida
variable {d L : ℕ} [NeZero L] {G : Type*}
  [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

theorem measurable_plaqueta (x : Sitio d L) (i j : Fin d) :
    Measurable (fun V : ElosP d L G => plaqueta (curry V) x i j) := by
  unfold plaqueta curry
  exact (((measurable_pi_apply (x,i)).mul (measurable_pi_apply (x+e i,j))).mul
    (measurable_pi_apply (x+e j,i)).inv).mul (measurable_pi_apply (x,j)).inv

theorem measurable_wilson {χ : G → ℝ} (hχ : Measurable χ) :
    Measurable (fun V : ElosP d L G => wilson χ (curry V)) := by
  unfold wilson
  exact Finset.measurable_sum _ (fun x _ =>
    Finset.measurable_sum _ (fun i _ =>
      Finset.measurable_sum _ (fun j _ =>
        measurable_const.sub (hχ.comp (measurable_plaqueta x i j)))))

theorem measurable_pesoWilson {χ : G → ℝ} (hχ : Measurable χ) (β : ℝ) :
    Measurable (pesoWilson (d := d) (L := L) χ β) := by
  unfold pesoWilson
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul (measurable_wilson hχ)))

theorem producer_measurable_class {χ : G → ℝ} (hχ : Measurable χ) (hc : Classe χ) (β : ℝ) :
    Measurable (pesoWilson (d := d) (L := L) χ β) ∧
      PesoInvariante (pesoWilson (d := d) (L := L) χ β) :=
  ⟨measurable_pesoWilson hχ β, wilson_peso_invariante hc β⟩

theorem original_consumer (μ : Measure G) [SigmaFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] {χ : G → ℝ} (hχ : Measurable χ) (hc : Classe χ) (β : ℝ)
    {O : ElosP d L G → ℝ≥0∞} (hO : Measurable O) (g : Calibre d L G) :
    ∫⁻ V, O (acaoP g V) * pesoWilson χ β V ∂(Measure.pi fun _ : Sitio d L × Fin d => μ) =
      ∫⁻ V, O V * pesoWilson χ β V ∂(Measure.pi fun _ : Sitio d L × Fin d => μ) :=
  wilson_esperanca_invariante μ hc β (measurable_pesoWilson hχ β) hO g

#print axioms measurable_plaqueta
#print axioms measurable_wilson
#print axioms measurable_pesoWilson
#print axioms producer_measurable_class
#print axioms original_consumer
end ATK.WilsonMeasurableProducer
