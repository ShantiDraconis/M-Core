import ATK.ZerosTruncados
import ATK.TruncamentoZero
import ATK.NecessidadeRH
import ATK.HurwitzJensen
import ATK.EtaCriterio
import ATK.Hexagrama

/-!
# A hipótese "existe um zero fora da linha" e o que ela quebra

`ZeroForaDaLinha` (em `ATK.ZerosTruncados`) é exatamente `¬ RiemannHypothesis` (`naoRH_iff`).
Ela entra aqui só como **hipótese explícita** de teoremas `ZeroForaDaLinha → C`; nada é postulado.

* `quebra`: cada reformulação `RiemannHypothesis ↔ X` já provada no ATK vira `ZeroForaDaLinha → ¬ X`.
  Instâncias: Báez-Duarte `DN`, Jensen, η, energia do hexagrama, colares, sistema `(k,d,y)`, dispersão.
* `cota_no_zero_truncado`: num zero de `ζ_N` (Euler–Maclaurin do kernel), `‖ζ(s)‖ ≤ ‖s‖·N^{−σ}/σ`.
  É o "indício" que o truncamento dá: `|ζ|` pequeno, não `ζ = 0`.
* `indicio_vira_zero` (Hurwitz no kernel): se zeros de `ζ_N` convergem para `ρ` com `0 < Re ρ < 1`,
  `Re ρ ≠ 1/2`, então `ρ` é zero exato e RH é falsa. Sem a convergência não há conclusão.
-/

open Complex Filter Topology

namespace ATK.QuebraNaoRH

open ATK.ZerosTruncados

theorem quebra {X : Prop} (h : RiemannHypothesis ↔ X) : ZeroForaDaLinha → ¬ X :=
  fun hz hx => naoRH_iff.mpr hz (h.mpr hx)

open ATK.Conditional.Riemann ATK.BaezDuarteBridge ATK.MellinRho ATK.EspectralDN ATK.NecessidadeBD in
theorem quebra_DN : ZeroForaDaLinha →
    ¬ Tendsto DN atTop (𝓝 0) := quebra ATK.NecessidadeRH.rh_iff_DN

theorem quebra_jensen : ZeroForaDaLinha →
    ¬ ∀ d n, ATK.Laguerre.RealRooted (ATK.JensenPolya.jensen ATK.JensenPolya.γXi d n) :=
  quebra ATK.Hurwitz.rh_iff_jensen

theorem quebra_eta : ZeroForaDaLinha → ¬ ATK.EtaCriterio.CriterioEta :=
  quebra ATK.EtaCriterio.rh_iff_criterioEta

theorem quebra_energia : ZeroForaDaLinha →
    ¬ ∀ ρ ∈ ATK.ZetaSimetria.Z, ATK.ClosedMath.Hexagrama.Eh ρ = 0 :=
  quebra ATK.ClosedMath.Hexagrama.rh_iff_energia

theorem quebra_colares : ZeroForaDaLinha →
    ¬ ∀ ε : ℝ, 0 < ε → ∀ s ∈ ATK.ZetaSimetria.Z, |s.re - 1 / 2| < ε :=
  quebra ATK.ZetaSimetria.riemann_iff_colares

theorem quebra_kdy : ZeroForaDaLinha →
    ¬ ∀ k d y : ℝ, ¬ ATK.TruncamentoZero.SolKDY k d y :=
  quebra ATK.TruncamentoZero.rh_iff_sem_solucao

theorem quebra_dispersao : ZeroForaDaLinha →
    ¬ ∀ T : ℝ, ATK.ZeroIncognito.dispersao T = 0 :=
  quebra ATK.ZeroIncognito.rh_iff_dispersao

/-- O indício do truncamento: num zero de `ζ_N`, `|ζ|` é limitado pela cota do resíduo. -/
theorem cota_no_zero_truncado {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    (h : ATK.TruncamentoZero.zetaN N s = 0) :
    ‖riemannZeta s‖ ≤ ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) := by
  have := ATK.TruncamentoZero.residuo_trunc hs hs1 hN
  rwa [h, sub_zero] at this

/-- **Hurwitz no kernel**: zeros truncados que convergem para fora da linha refutam RH. -/
theorem indicio_vira_zero {ρN : ℕ → ℂ} {ρ : ℂ} (hlim : Tendsto ρN atTop (𝓝 ρ))
    (hzero : ∀ᶠ N in atTop, ATK.TruncamentoZero.zetaN N (ρN N) = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hfora : ρ.re ≠ 1 / 2) : ¬ RiemannHypothesis := by
  have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
  exact naoRH_iff.mpr
    ⟨ρ, ATK.TruncamentoZero.limite_de_zeros_truncados h0 hρ1 hlim hzero, h0, h1, hfora⟩

/-- Na direção contrária: se RH vale, todo limite de zeros truncados na faixa está na linha. -/
theorem rh_limite_na_linha (hRH : RiemannHypothesis) {ρN : ℕ → ℂ} {ρ : ℂ}
    (hlim : Tendsto ρN atTop (𝓝 ρ))
    (hzero : ∀ᶠ N in atTop, ATK.TruncamentoZero.zetaN N (ρN N) = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : ρ.re = 1 / 2 := by
  by_contra h; exact indicio_vira_zero hlim hzero h0 h1 h hRH

end ATK.QuebraNaoRH

#print axioms ATK.QuebraNaoRH.quebra_DN
#print axioms ATK.QuebraNaoRH.quebra_jensen
#print axioms ATK.QuebraNaoRH.quebra_eta
#print axioms ATK.QuebraNaoRH.quebra_energia
#print axioms ATK.QuebraNaoRH.quebra_colares
#print axioms ATK.QuebraNaoRH.quebra_kdy
#print axioms ATK.QuebraNaoRH.quebra_dispersao
#print axioms ATK.QuebraNaoRH.cota_no_zero_truncado
#print axioms ATK.QuebraNaoRH.indicio_vira_zero
#print axioms ATK.QuebraNaoRH.rh_limite_na_linha
