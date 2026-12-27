import ATK.WilsonSitePositivity
import ATK.A1ConcreteWilson

namespace MCore.YangMills.A1

/-- Exact declaration from the historical Hardening.lean: the test and
pairing are now supplied by the actual Wilson lattice below. -/
structure ReflectionPositivityData (C : RegulatedYM4Construction) where
  Test : Type
  reflect : Test → Test
  pairing : Test → Test → ℂ
  hermitianReflection : ∀ f, pairing (reflect f) f = star (pairing f (reflect f))
  nonnegative : ∀ f, 0 ≤ (pairing (reflect f) f).re

end MCore.YangMills.A1

namespace ATK.WilsonSiteComplex
open ATK.WilsonSitePositivity ATK.WilsonSiteReflection ATK.WilsonSiteProduct
open ATK.BaseRedeCalibre ATK.BaseWilsonMedida ATK.SpecialUnitaryWilsonProducer
open MeasureTheory
open scoped ComplexConjugate
variable {d m : ℕ} [NeZero (2*m)] {N : Type*} [Fintype N] [DecidableEq N]

noncomputable local instance suMeasurable : MeasurableSpace (SU N) := borel _
local instance suBorel : BorelSpace (SU N) := ⟨rfl⟩
local instance suInv : ContinuousInv (SU N) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val

theorem halfCoordinates_measurable (τ : Fin d) :
    Measurable (halfCoordinates (m := m) (N := N) τ) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval (fun b => measurable_pi_apply b.1)
  · exact Measurable.of_eval (fun p => measurable_pi_apply p.1)

theorem reflectP_measurable (τ : Fin d) :
    Measurable (reflectP (m := m) (N := N) τ) := by
  apply Measurable.of_eval
  intro p
  rcases p with ⟨x,i⟩
  by_cases hi : i = τ
  · change Measurable (fun V : ElosP d (2*m) (SU N) =>
      if i = τ then (V (site τ x - e τ,i))⁻¹ else V (site τ x,i))
    simp only [if_pos hi]
    exact (measurable_pi_apply _).inv
  · change Measurable (fun V : ElosP d (2*m) (SU N) =>
      if i = τ then (V (site τ x - e τ,i))⁻¹ else V (site τ x,i))
    simp only [if_neg hi]
    exact measurable_pi_apply _

theorem reflectP_involution (τ : Fin d) (V : ElosP d (2*m) (SU N)) :
    reflectP τ (reflectP τ V) = V := by
  funext p
  exact congrFun (congrFun (links_involution τ (curry V)) p.1) p.2

theorem complex_reflection_positive (τ : Fin d) (β : ℝ)
    (f : HalfConfig (m := m) τ N → ℂ) (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ bx, ‖f bx‖ ≤ C) :
    0 ≤ (∫ V, conj (f (halfCoordinates τ (reflectP τ V))) *
      f (halfCoordinates τ V) ∂(suWilson (N := N) d (2*m) β)).re := by
  let μ := suWilson (N := N) d (2*m) β
  let J : ElosP d (2*m) (SU N) → ℂ :=
    fun V => conj (f (halfCoordinates τ (reflectP τ V))) * f (halfCoordinates τ V)
  letI : IsProbabilityMeasure μ := actual_su_probability β
  have h₁ := hf.comp (halfCoordinates_measurable (m := m) (N := N) τ)
  have h₂ := h₁.comp (reflectP_measurable τ)
  have hj : Measurable J := (Complex.continuous_conj.measurable.comp h₂).mul h₁
  have hi : Integrable J μ := by
    apply Integrable.of_bound hj.aestronglyMeasurable (C*C)
    apply ae_of_all _
    intro V
    unfold J
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hb _) (hb _) (norm_nonneg _) hC
  have hr : Integrable (fun V => (f (halfCoordinates τ V)).re *
      (f (halfCoordinates τ (reflectP τ V))).re) μ := by
    apply Integrable.of_bound ((Complex.continuous_re.measurable.comp h₁).mul
      (Complex.continuous_re.measurable.comp h₂)).aestronglyMeasurable (C*C)
    apply ae_of_all _
    intro V
    change ‖(f (halfCoordinates τ V)).re * (f (halfCoordinates τ (reflectP τ V))).re‖ ≤ C*C
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans (hb _))
      ((Complex.abs_re_le_norm _).trans (hb _)) (abs_nonneg _) hC
  have him : Integrable (fun V => (f (halfCoordinates τ V)).im *
      (f (halfCoordinates τ (reflectP τ V))).im) μ := by
    apply Integrable.of_bound ((Complex.continuous_im.measurable.comp h₁).mul
      (Complex.continuous_im.measurable.comp h₂)).aestronglyMeasurable (C*C)
    apply ae_of_all _
    intro V
    change ‖(f (halfCoordinates τ V)).im * (f (halfCoordinates τ (reflectP τ V))).im‖ ≤ C*C
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((Complex.abs_im_le_norm _).trans (hb _))
      ((Complex.abs_im_le_norm _).trans (hb _)) (abs_nonneg _) hC
  change 0 ≤ (∫ V, J V ∂μ).re
  rw [← RCLike.re_eq_complex_re, ← integral_re hi]
  have he : (fun V => RCLike.re (J V)) = fun V =>
      (f (halfCoordinates τ V)).re * (f (halfCoordinates τ (reflectP τ V))).re +
      (f (halfCoordinates τ V)).im * (f (halfCoordinates τ (reflectP τ V))).im := by
    funext V
    simp [J, RCLike.re_eq_complex_re, Complex.mul_re]
    ring
  rw [he, integral_add hr him]
  exact add_nonneg
    (actual_su_reflection_positive τ β (fun x => (f x).re)
      (Complex.continuous_re.measurable.comp hf) hC (fun x => (Complex.abs_re_le_norm _).trans (hb x)))
    (actual_su_reflection_positive τ β (fun x => (f x).im)
      (Complex.continuous_im.measurable.comp hf) hC (fun x => (Complex.abs_im_le_norm _).trans (hb x)))

/-- Bounded measurable positive-half test functions; no restriction to constants. -/
def TestFunction (τ : Fin d) (N : Type*) [Fintype N] [DecidableEq N] [MeasurableSpace (SU N)] :=
  {f : HalfConfig (m := m) τ N → ℂ // Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C}

abbrev Test (τ : Fin d) (N : Type*) [Fintype N] [DecidableEq N] [MeasurableSpace (SU N)] :=
  Bool × TestFunction (m := m) τ N

def reflectTest (τ : Fin d) (T : Test (m := m) τ N) : Test (m := m) τ N :=
  (!T.1,T.2)

def evaluate (τ : Fin d) (T : Test (m := m) τ N) (V : ElosP d (2*m) (SU N)) : ℂ :=
  T.2.val (halfCoordinates τ (if T.1 then reflectP τ V else V))

noncomputable def pairing (τ : Fin d) (β : ℝ) (T U : Test (m := m) τ N) : ℂ :=
  ∫ V, conj (evaluate τ T V) * evaluate τ U V ∂(suWilson (N := N) d (2*m) β)

theorem pairing_hermitian (τ : Fin d) (β : ℝ) (T U : Test (m := m) τ N) :
    pairing τ β T U = star (pairing τ β U T) := by
  unfold pairing
  rw [show star (∫ V, conj (evaluate τ U V) * evaluate τ T V
    ∂(suWilson (N := N) d (2*m) β)) = conj (∫ V, conj (evaluate τ U V) * evaluate τ T V
    ∂(suWilson (N := N) d (2*m) β)) by rfl, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with V
  simp [mul_comm]

theorem pairing_reflection_nonnegative (τ : Fin d) (β : ℝ) (T : Test (m := m) τ N) :
    0 ≤ (pairing τ β (reflectTest τ T) T).re := by
  rcases T with ⟨s,f⟩
  obtain ⟨C,hC,hb⟩ := f.property.2
  cases s
  · simpa [pairing, reflectTest, evaluate] using
      complex_reflection_positive τ β f.val f.property.1 hC hb
  · have he := pairing_hermitian τ β (reflectTest τ (true,f)) (true,f)
    have h : 0 ≤ (pairing τ β (true,f) (false,f)).re := by
      simpa [pairing, evaluate] using
        complex_reflection_positive τ β f.val f.property.1 hC hb
    rw [he]
    simpa [reflectTest] using h

open ATK.A1ConcreteWilson

def evenVolume (m : ℕ) [NeZero (2*m)] : Volume := ⟨2*m, NeZero.pos _⟩

/-- The genuine complex positivity assertion on every even-volume fiber
of the original concrete Wilson family. -/
def EvenReflection (n : ℕ) (β : Cutoff → Volume → ℝ) : Prop :=
  ∀ (a : Cutoff) (m : ℕ) [NeZero (2*m)] (τ : Fin 4)
    (f : HalfConfig (m := m) τ (Fin n) → ℂ), Measurable f →
    ∀ C : ℝ, 0 ≤ C → (∀ x, ‖f x‖ ≤ C) →
    0 ≤ (∫ V, conj (f (halfCoordinates τ (reflectP τ V))) *
      f (halfCoordinates τ V) ∂(suWilson (N := Fin n) 4 (2*m) (β a (evenVolume m)))).re

theorem concrete_even_reflection (n : ℕ) (β : Cutoff → Volume → ℝ) :
    EvenReflection n β := by
  intro a m hm τ f hf C hC hb
  exact complex_reflection_positive τ (β a (evenVolume m)) f hf hC hb

/-- Exact original typed producer for an actual even lattice fiber of the
concrete Wilson family, with the same cutoff and volume in the pairing. -/
noncomputable def original_B3_fiber (n : ℕ) (β : Cutoff → Volume → ℝ) (transfer : Prop)
    (a : Cutoff) (m : ℕ) [NeZero (2*m)] (τ : Fin 4) :
    MCore.YangMills.A1.ReflectionPositivityData
      (construction n β (EvenReflection n β) transfer) where
  Test := Test (m := m) τ (Fin n)
  reflect := reflectTest τ
  pairing := pairing τ (β a (evenVolume m))
  hermitianReflection := fun T => pairing_hermitian τ _ (reflectTest τ T) T
  nonnegative := pairing_reflection_nonnegative τ _

theorem B3_original_nonempty (n : ℕ) (β : Cutoff → Volume → ℝ) (transfer : Prop)
    (a : Cutoff) (m : ℕ) [NeZero (2*m)] (τ : Fin 4) :
    Nonempty (MCore.YangMills.A1.ReflectionPositivityData
      (construction n β (EvenReflection n β) transfer)) :=
  ⟨original_B3_fiber n β transfer a m τ⟩

#print axioms halfCoordinates_measurable
#print axioms reflectP_measurable
#print axioms reflectP_involution
#print axioms complex_reflection_positive
#print axioms pairing_hermitian
#print axioms pairing_reflection_nonnegative
#print axioms concrete_even_reflection
#print axioms original_B3_fiber
#print axioms B3_original_nonempty
end ATK.WilsonSiteComplex
