import ATK.PerelmanNSAxialGain
import ATK.LigacaoNS

/-! Pointwise bridge to the genuine Clay-A velocity-gradient definition.
Does not establish the global enstrophy/curl identity or the PDE derivative
of enstrophy. -/
noncomputable section
open MeasureTheory
namespace ATK.PerelmanNSAxialPhysical
open ATK.LigacaoNS ATK.PerelmanNSAxialGain

def jacobian (u : E3 → E3) (x : E3) (i j : Fin 3) : ℝ :=
  dX j u x i

def vorticity (u : E3 → E3) (x : E3) : Fin 3 → ℝ :=
  ![jacobian u x 2 1 - jacobian u x 1 2,
    jacobian u x 0 2 - jacobian u x 2 0,
    jacobian u x 1 0 - jacobian u x 0 1]

def axialDensity (u : E3 → E3) (x : E3) : ℝ :=
  stretch3 (strain3 (jacobian u x)) (direction3 (vorticity u x))

theorem physical_pointwise_identity (u : E3 → E3) (x : E3) :
    stretch3 (jacobian u x) (vorticity u x) =
      weight3 (vorticity u x)*axialDensity u x :=
  stretch3_axial_identity _ _

theorem physical_integral_identity (u : E3 → E3) :
    (∫ x : E3, stretch3 (jacobian u x) (vorticity u x)) =
      ∫ x : E3, weight3 (vorticity u x)*axialDensity u x :=
  stretching_integral_axial_identity volume (jacobian u) (vorticity u)

/-- Pointwise curl norm bound by the actual gradient energy density.
The equality of their spatial integrals under divergence-free and
decay is a different integration-by-parts theorem. -/
theorem curl_weight_le_twice_gradSq (u : E3 → E3) (x : E3) :
    weight3 (vorticity u x) ≤ 2*gradSq u x := by
  simp [vorticity, weight3, jacobian, gradSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith [sq_nonneg (dX 1 u x 2 + dX 2 u x 1),
    sq_nonneg (dX 2 u x 0 + dX 0 u x 2),
    sq_nonneg (dX 0 u x 1 + dX 1 u x 0),
    sq_nonneg (dX 0 u x 0), sq_nonneg (dX 1 u x 1), sq_nonneg (dX 2 u x 2)]

theorem integrable_curl_weight (u : E3 → E3)
    (hgrad : Integrable (gradSq u))
    (hmeas : AEStronglyMeasurable (fun x => weight3 (vorticity u x))) :
    Integrable (fun x => weight3 (vorticity u x)) := by
  apply (hgrad.const_mul 2).mono' hmeas
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (weight3_nonneg _)]
  exact curl_weight_le_twice_gradSq u x

theorem jacobian_continuous (u : E3 → E3) (hu : ContDiff ℝ 1 u)
    (i j : Fin 3) : Continuous (fun x => jacobian u x i j) := by
  have hc : Continuous (fun x : E3 => (fderiv ℝ u x) (e j)) :=
    (hu.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)
  exact (EuclideanSpace.proj i).continuous.comp hc

theorem curl_weight_continuous (u : E3 → E3) (hu : ContDiff ℝ 1 u) :
    Continuous (fun x => weight3 (vorticity u x)) := by
  change Continuous (fun x : E3 =>
    (jacobian u x 2 1 - jacobian u x 1 2)^2 +
    (jacobian u x 0 2 - jacobian u x 2 0)^2 +
    (jacobian u x 1 0 - jacobian u x 0 1)^2)
  exact (((jacobian_continuous u hu 2 1).sub (jacobian_continuous u hu 1 2)).pow 2).add
    (((jacobian_continuous u hu 0 2).sub (jacobian_continuous u hu 2 0)).pow 2) |>.add
    (((jacobian_continuous u hu 1 0).sub (jacobian_continuous u hu 0 1)).pow 2)

theorem integrable_curl_weight_of_C1 (u : E3 → E3) (hu : ContDiff ℝ 1 u)
    (hgrad : Integrable (gradSq u)) :
    Integrable (fun x => weight3 (vorticity u x)) :=
  integrable_curl_weight u hgrad (curl_weight_continuous u hu).aestronglyMeasurable

end ATK.PerelmanNSAxialPhysical
#print axioms ATK.PerelmanNSAxialPhysical.physical_pointwise_identity
#print axioms ATK.PerelmanNSAxialPhysical.physical_integral_identity

#print axioms ATK.PerelmanNSAxialPhysical.curl_weight_le_twice_gradSq
#print axioms ATK.PerelmanNSAxialPhysical.integrable_curl_weight

#print axioms ATK.PerelmanNSAxialPhysical.jacobian_continuous
#print axioms ATK.PerelmanNSAxialPhysical.curl_weight_continuous
#print axioms ATK.PerelmanNSAxialPhysical.integrable_curl_weight_of_C1
