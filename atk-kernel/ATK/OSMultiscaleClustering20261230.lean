import ATK.OSPolynomialClustering20261230
import ATK.MultiscaleSpectralTangent20261230
open scoped InnerProductSpace BigOperators
namespace ATK.OSMultiscaleClustering

theorem multiscale_polynomial_bound {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (n : ι → ℕ) {t : ℝ} (ht : 0≤t)
    (ha : ∀ j ∈ S, 0≤a j) :
    (∏ j ∈ S, (1+a j*t)^n j) ≤
      (∏ j ∈ S, (max 1 (a j))^n j)*(1+t)^(∑ j ∈ S,n j) := by
  calc
    _ ≤ ∏ j ∈ S, (max 1 (a j)*(1+t))^n j := by
      apply Finset.prod_le_prod₀
      · intro j hj; positivity [ha j hj]
      · intro j hj
        apply pow_le_pow_left₀ (by positivity [ha j hj])
        have h := mul_le_mul_of_nonneg_right (le_max_right 1 (a j)) ht
        linarith [le_max_left 1 (a j)]
    _ = _ := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem lacuna_OS_multiscale {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ATK.OSTransferencia.DadosOS V) {m : ℝ}
    (hclu : ∀ f : V, ∃ q : ℕ, ∃ a : Fin q → ℝ, ∃ n : Fin q → ℕ, ∃ C : ℝ,
      0≤C ∧ (∀ j,0≤a j) ∧ ∀ t,0≤t →
        ‖D.B f (D.S t f) - D.B f D.Ω * D.B D.Ω f‖ ≤
          C*(∏ j, (1+a j*t)^n j)*Real.exp (-(m*t)))
    (w : D.Hil) (hw : ⟪D.ι D.Ω,w⟫_ℂ = 0) (t : ℝ) (ht : 0≤t) :
    ‖D.P t w‖ ≤ Real.exp (-(m*t))*‖w‖ := by
  apply ATK.OSPolynomialClustering.lacuna_OS_polynomial D _ w hw t ht
  intro f
  obtain ⟨q,a,n,C,hC,ha,h⟩ := hclu f
  let K := ∏ j, (max 1 (a j))^n j
  have hK : 0≤K := Finset.prod_nonneg (fun j _ => pow_nonneg (le_trans zero_le_one (le_max_left 1 (a j))) _)
  refine ⟨C*K,mul_nonneg hC hK,∑ j,n j, ?_⟩
  intro s hs
  have h' := multiscale_polynomial_bound Finset.univ a n hs (fun j _ => ha j)
  calc
    _ ≤ C*(∏ j, (1+a j*s)^n j)*Real.exp (-(m*s)) := h s hs
    _ ≤ C*(K*(1+s)^(∑ j,n j))*Real.exp (-(m*s)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' hC) (Real.exp_pos _).le
    _ = _ := by ring

#print axioms multiscale_polynomial_bound
#print axioms lacuna_OS_multiscale
end ATK.OSMultiscaleClustering
