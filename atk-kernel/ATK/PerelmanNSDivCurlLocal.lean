import ATK.PerelmanNSAxialPhysical
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Local div-curl algebra on the exact M-Core E3 differential operators.
No Fourier estimates, integration by parts or terminal regularity are asserted. -/
noncomputable section
namespace ATK.PerelmanNSDivCurlLocal
open ATK.LigacaoNS ATK.PerelmanNSAxialPhysical

def entry (i j : Fin 3) : (E3 →L[ℝ] E3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ E3 (e j))

def second (u : E3 → E3) (x : E3) (i j k : Fin 3) : ℝ :=
  (fderiv ℝ (fderiv ℝ u) x (e k) (e j)) i

theorem jacobian_hasFDeriv (u : E3 → E3) (hu : ContDiff ℝ 2 u)
    (x : E3) (i j : Fin 3) :
    HasFDerivAt (fun y => jacobian u y i j)
      ((entry i j).comp (fderiv ℝ (fderiv ℝ u) x)) x := by
  have hf : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := (entry i j).hasFDerivAt.comp x (hf x).hasFDerivAt
  exact h

theorem jacobian_dX (u : E3 → E3) (hu : ContDiff ℝ 2 u)
    (x : E3) (i j k : Fin 3) :
    dX k (fun y => jacobian u y i j) x = second u x i j k := by
  rw [dX, (jacobian_hasFDeriv u hu x i j).fderiv]
  rfl

theorem second_symm (u : E3 → E3) (hu : ContDiff ℝ 2 u)
    (x : E3) (i j k : Fin 3) :
    second u x i j k = second u x i k j := by
  exact congrArg (fun v : E3 => v i)
    ((hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq (e k) (e j))

theorem dX_sub_components (u : E3 → E3) (hu : ContDiff ℝ 2 u)
    (x : E3) (i j a b k : Fin 3) :
    dX k (fun y => jacobian u y i j - jacobian u y a b) x =
      second u x i j k - second u x a b k := by
  have h := (jacobian_hasFDeriv u hu x i j).sub (jacobian_hasFDeriv u hu x a b)
  change HasFDerivAt (fun y => jacobian u y i j - jacobian u y a b) _ x at h
  rw [dX, h.fderiv]
  rfl

/-- Differentiated incompressibility: trace of the Hessian slice is zero. -/
theorem divergence_second_zero (u : E3 → E3) (hu : ContDiff ℝ 2 u)
    (hd : ∀ x, div u x = 0) (x : E3) (k : Fin 3) :
    second u x 0 0 k + second u x 1 1 k + second u x 2 2 k = 0 := by
  have h := ((jacobian_hasFDeriv u hu x 0 0).add
      (jacobian_hasFDeriv u hu x 1 1)).add (jacobian_hasFDeriv u hu x 2 2)
  have he : (fun y => jacobian u y 0 0 + jacobian u y 1 1 + jacobian u y 2 2) =
      (fun _ : E3 => (0 : ℝ)) := by
    funext y
    have hh := hd y
    simpa [div, Fin.sum_univ_three, jacobian] using hh
  change HasFDerivAt (fun y => jacobian u y 0 0 + jacobian u y 1 1 + jacobian u y 2 2) _ x at h
  rw [he] at h
  have hf := congrArg (fun L : E3 →L[ℝ] ℝ => L (e k)) h.fderiv
  simpa [second, entry, dX] using hf.symm

def curlCurl (u : E3 → E3) (x : E3) : Fin 3 → ℝ :=
  ![dX 1 (fun y => vorticity u y 2) x - dX 2 (fun y => vorticity u y 1) x,
    dX 2 (fun y => vorticity u y 0) x - dX 0 (fun y => vorticity u y 2) x,
    dX 0 (fun y => vorticity u y 1) x - dX 1 (fun y => vorticity u y 0) x]

/-- Laplacian coordinate is the sum of three diagonal second partials. -/
theorem lap_second (u : E3 → E3) (hu : ContDiff ℝ 2 u)
    (x : E3) (i : Fin 3) :
    lap u x i = second u x i 0 0 + second u x i 1 1 + second u x i 2 2 := by
  -- differentiate the vector-valued directional derivative first
  have hf : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h (j : Fin 3) : dX j (dX j u) x i = second u x i j j := by
    have hh := (ContinuousLinearMap.apply ℝ E3 (e j)).hasFDerivAt.comp x (hf x).hasFDerivAt
    change HasFDerivAt (dX j u) _ x at hh
    rw [dX, hh.fderiv]
    rfl
  simp [lap, Fin.sum_univ_three, h]

/-- The familiar curl-curl identity at each coordinate of a genuine
divergence-free C² velocity field, without a spectral assumption. -/
theorem lap_eq_neg_curlCurl (u : E3 → E3) (hu : ContDiff ℝ 2 u)
    (hd : ∀ x, div u x = 0) (x : E3) (i : Fin 3) :
    lap u x i = - curlCurl u x i := by
  rw [lap_second u hu x i]
  fin_cases i
  · have h := divergence_second_zero u hu hd x 0
    change second u x 0 0 0 + second u x 0 1 1 + second u x 0 2 2 = -(dX 1 (fun y => jacobian u y 1 0 - jacobian u y 0 1) x -
        dX 2 (fun y => jacobian u y 0 2 - jacobian u y 2 0) x)
    rw [dX_sub_components u hu, dX_sub_components u hu]
    rw [second_symm u hu x 1 0 1, second_symm u hu x 2 0 2]
    linarith
  · have h := divergence_second_zero u hu hd x 1
    change second u x 1 0 0 + second u x 1 1 1 + second u x 1 2 2 = -(dX 2 (fun y => jacobian u y 2 1 - jacobian u y 1 2) x -
        dX 0 (fun y => jacobian u y 1 0 - jacobian u y 0 1) x)
    rw [dX_sub_components u hu, dX_sub_components u hu]
    rw [second_symm u hu x 2 1 2, second_symm u hu x 0 1 0]
    linarith
  · have h := divergence_second_zero u hu hd x 2
    change second u x 2 0 0 + second u x 2 1 1 + second u x 2 2 2 = -(dX 0 (fun y => jacobian u y 0 2 - jacobian u y 2 0) x -
        dX 1 (fun y => jacobian u y 2 1 - jacobian u y 1 2) x)
    rw [dX_sub_components u hu, dX_sub_components u hu]
    rw [second_symm u hu x 0 2 0, second_symm u hu x 1 2 1]
    linarith

end ATK.PerelmanNSDivCurlLocal
#print axioms ATK.PerelmanNSDivCurlLocal.jacobian_hasFDeriv
#print axioms ATK.PerelmanNSDivCurlLocal.jacobian_dX
#print axioms ATK.PerelmanNSDivCurlLocal.second_symm
#print axioms ATK.PerelmanNSDivCurlLocal.divergence_second_zero
#print axioms ATK.PerelmanNSDivCurlLocal.lap_second
#print axioms ATK.PerelmanNSDivCurlLocal.lap_eq_neg_curlCurl
