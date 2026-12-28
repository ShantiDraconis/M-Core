import ATK.N6XiConjugate
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
open Complex Filter Topology
open scoped ComplexConjugate
namespace ATK.N6ZetaConjugate
open ATK.BaseRiemannXi
/- Exact historical order comparison from ATK.ZeroClasses.Jensen, with the
local analytic xi lemma replayed directly from differentiability. -/
theorem ordem_zeta_eq_xi {ρ : ℂ} (hre : 0 < ρ.re) (h1 : ρ ≠ 1) :
    analyticOrderAt riemannZeta ρ = analyticOrderAt riemannXi ρ := by
  have h0 : ρ ≠ 0 := by
    rintro rfl
    simp at hre
  set g : ℂ → ℂ := fun s => 2 * (Gammaℝ s)⁻¹ / (s * (s - 1)) with hg
  have hga : AnalyticAt ℂ g ρ := by
    have hGi : AnalyticAt ℂ (fun s => (Gammaℝ s)⁻¹) ρ := differentiable_Gammaℝ_inv.analyticAt ρ
    have hp : AnalyticAt ℂ (fun s : ℂ => s * (s - 1)) ρ :=
      analyticAt_id.mul (analyticAt_id.sub analyticAt_const)
    exact (analyticAt_const.mul hGi).div hp (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  have hg0 : g ρ ≠ 0 := by
    simp only [hg]
    exact div_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hre)))
      (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  have hev : riemannZeta =ᶠ[𝓝 ρ] riemannXi * g := by
    have e1 : ∀ᶠ s in 𝓝 ρ, 0 < s.re :=
      (Complex.continuous_re.tendsto ρ).eventually (lt_mem_nhds hre)
    have e2 : ∀ᶠ s in 𝓝 ρ, s ≠ 1 := eventually_ne_nhds h1
    filter_upwards [e1, e2] with s hs hs1
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    have hG := Gammaℝ_ne_zero_of_re_pos hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    simp only [Pi.mul_apply, hg]
    rw [riemannXi_eq_zeta hs0 hs1 hG]
    field_simp
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul (differentiable_riemannXi.analyticAt ρ) hga,
    analyticOrderAt_eq_zero.mpr (Or.inr hg0), add_zero]

theorem ordemNat_zeta_eq_xi {ρ : ℂ} (hre : 0 < ρ.re) (h1 : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta ρ = analyticOrderNatAt riemannXi ρ := by
  unfold analyticOrderNatAt
  rw [ordem_zeta_eq_xi hre h1]


theorem zeta_order_conjugate {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    analyticOrderNatAt riemannZeta (conj z) = analyticOrderNatAt riemannZeta z := by
  have hn : z ≠ 1 := by
    intro h
    rw [h,Complex.one_re] at h1
    exact (lt_irrefl _ h1)
  have hnc : conj z ≠ 1 := by
    intro h
    apply hn
    have hh := congrArg (conj : ℂ → ℂ) h
    simpa using hh
  have h0c : 0 < (conj z).re := by simpa using h0
  rw [ordemNat_zeta_eq_xi h0c hnc,ordemNat_zeta_eq_xi h0 hn]
  exact ATK.N6XiConjugate.xi_conjugate_order z

end ATK.N6ZetaConjugate
#print axioms ATK.N6ZetaConjugate.ordem_zeta_eq_xi
#print axioms ATK.N6ZetaConjugate.ordemNat_zeta_eq_xi
#print axioms ATK.N6ZetaConjugate.zeta_order_conjugate
