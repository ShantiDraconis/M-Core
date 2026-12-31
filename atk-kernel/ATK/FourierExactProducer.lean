import ATK.PlancherelL1L2
open MeasureTheory FourierTransform SchwartzMap
namespace MCore.RH.R0
open scoped FourierTransform
def PinnedFourierPlancherel : Prop :=
  ∀ g : ℝ → ℂ,
    Integrable g volume →
    MemLp g 2 volume →
      (∫ u : ℝ, Complex.normSq (g u)) =
        ∫ ξ : ℝ, Complex.normSq (𝓕 g ξ)


def FourierIntegralPlancherel : Prop :=
  ∀ g : ℝ → ℂ,
    Integrable g volume →
    MemLp g 2 volume →
    (∫ y : ℝ, ‖𝓕 g y‖ ^ 2) = ∫ u : ℝ, ‖g u‖ ^ 2


def ClassicalFourierLocallyIntegrable : Prop :=
  ∀ (f : ℝ → ℂ), Integrable f volume →
    LocallyIntegrable (fun y : ℝ => 𝓕 f y) volume

/--
The exact missing Fubini/duality identity: the classical Fourier integral
of an L1 function represents the Fourier transform of its associated
tempered distribution when tested against Schwartz functions.
-/
def L1FourierTemperedPairing : Prop :=
  ∀ (f : ℝ → ℂ), Integrable f volume →
    ∀ g : SchwartzMap ℝ ℂ,
      (∫ y : ℝ, g y * 𝓕 f y) =
        ∫ x : ℝ, (𝓕 g) x * f x


/--
After local integrability and the pairing identity, uniqueness of locally
integrable representatives is the only logical step required to recover
the a.e. equality used by L1L2FourierCompatibility.
-/
def FourierRepresentativeUniquenessStep : Prop :=
  ∀ (f : ℝ → ℂ) (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume),
    (∀ g : SchwartzMap ℝ ℂ,
      (∫ y : ℝ, g y * 𝓕 f y) =
        ∫ x : ℝ, (𝓕 g) x * f x) →
    (((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) (hf2.toLp f) : ℝ → ℂ)
      =ᵐ[volume] fun y : ℝ => 𝓕 f y)

/-- Exact narrowed generic frontier for D3. -/
def D3GenericFourierCore : Prop :=
  ClassicalFourierLocallyIntegrable ∧
  L1FourierTemperedPairing ∧
  FourierRepresentativeUniquenessStep


theorem pinnedFourierPlancherel_proved : PinnedFourierPlancherel := by
  intro g hg1 hg2
  simpa only [Complex.normSq_eq_norm_sq] using (ATK.PlancherelL1L2.integral_norm_sq_fourier hg1 hg2).symm

theorem fourierIntegralPlancherel_proved : FourierIntegralPlancherel := by
  intro g hg1 hg2
  exact ATK.PlancherelL1L2.integral_norm_sq_fourier hg1 hg2

theorem d3GenericFourierCore_proved : D3GenericFourierCore := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    exact (ATK.PlancherelL1L2.continuous_fourier hf).locallyIntegrable
  · intro f hf g
    have h := ATK.PlancherelL1L2.integral_fourier_mul hf g.integrable
    simpa only [SchwartzMap.fourier_coe, mul_comm] using h
  · intro f hf1 hf2 _
    exact ATK.PlancherelL1L2.fourier_toLp_ae_eq hf1 hf2

#print axioms pinnedFourierPlancherel_proved
#print axioms fourierIntegralPlancherel_proved
#print axioms d3GenericFourierCore_proved
def L1L2FourierCompatibility : Prop :=
  ∀ (f : ℝ → ℂ), Integrable f volume → ∀ hf2 : MemLp f 2 volume,
    ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) (hf2.toLp f) : ℝ → ℂ)
      =ᵐ[volume] fun y : ℝ => 𝓕 f y


theorem l1l2FourierCompatibility_of_core
    (hcore : D3GenericFourierCore) :
    L1L2FourierCompatibility := by
  intro f hf1 hf2
  exact hcore.2.2 f hf1 hf2 (hcore.2.1 f hf1)


theorem l1l2FourierCompatibility_proved : L1L2FourierCompatibility := l1l2FourierCompatibility_of_core d3GenericFourierCore_proved
#print axioms l1l2FourierCompatibility_proved

end MCore.RH.R0
