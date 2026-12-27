import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Birch e Swinnerton-Dyer — enunciado limpo

Fonte do enunciado: A. Wiles, *The Birch and Swinnerton-Dyer Conjecture* (descrição oficial do
Clay Mathematics Institute): para uma curva elíptica `E` sobre `ℚ`, a expansão de Taylor de
`L(E,s)` em `s = 1` tem a forma `c (s−1)^r + …` com `c ≠ 0` e `r = posto E(ℚ)`.

Ingredientes, todos de Mathlib:
* `E : WeierstrassCurve ℚ` com `[E.IsElliptic]` (discriminante não nulo);
* `E(ℚ) = E.toAffine.Point` com a lei de grupo de Mathlib;
* posto = `Module.rank ℤ E(ℚ)` (cardinal; não depende do teorema de Mordell–Weil, que não está
  em Mathlib);
* `L(E,s) = E.LSeries s`, a série de Dirichlet de `WeierstrassCurve.LFunction` (Silverman):
  produto de Euler sobre os primos com o modelo minimal local em cada primo, fator
  `1 − aₚT + pT²` (boa redução), `1 − T` (multiplicativa partida), `1 + T` (multiplicativa
  não partida), `1` (aditiva);
* a série converge para `Re s > 3/2`; a ordem em `s = 1` exige a continuação analítica a `ℂ`
  (teorema de Wiles, Breuil–Conrad–Diamond–Taylor, que não está em Mathlib). Por isso o enunciado
  pede uma função inteira `L` que coincide com a série em `Re s > 3/2`. Pelo princípio da
  identidade essa `L` é única (`continuation_unique` abaixo), então a ordem em `s = 1` está bem
  definida.

Sem axiomas, `sorry` ou marcadores. `OPEN_MATH = true`.
-/

namespace ClayBSD

/-- O grupo de Mordell–Weil `E(ℚ)`. -/
abbrev MordellWeil (E : WeierstrassCurve ℚ) := E.toAffine.Point

/-- Posto algébrico de `E(ℚ)`. -/
noncomputable def algebraicRank (E : WeierstrassCurve ℚ) : Cardinal :=
  Module.rank ℤ (MordellWeil E)

/-- `L` é a continuação analítica de `L(E,s)` a `ℂ`. -/
def IsContinuation (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re →
      LSeriesSummable (fun n => ((E.LFunction n : ℤ) : ℂ)) s ∧ L s = E.LSeries s

/-- BSD para uma curva: `ord_{s=1} L(E,s) = posto E(ℚ)`. -/
def Statement (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  ∃ L : ℂ → ℂ, IsContinuation E L ∧ (analyticOrderAt L 1 : Cardinal) = algebraicRank E

/-- O problema do Clay: BSD para toda curva elíptica sobre `ℚ`. -/
def Conjecture : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Statement E

/-- Teste: a continuação é única, então `ord_{s=1}` não depende da escolha de `L`. -/
theorem continuation_unique (E : WeierstrassCurve ℚ) {L₁ L₂ : ℂ → ℂ}
    (h₁ : IsContinuation E L₁) (h₂ : IsContinuation E L₂) : L₁ = L₂ := by
  have hU : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by norm_num
  have hev : L₁ =ᶠ[nhds 2] L₂ :=
    Filter.eventually_of_mem (hU.mem_nhds h2) fun s hs =>
      ((h₁.2 s hs).2).trans ((h₂.2 s hs).2).symm
  funext s
  have a₁ : AnalyticOnNhd ℂ L₁ Set.univ := fun z _ => h₁.1.analyticAt z
  have a₂ : AnalyticOnNhd ℂ L₂ Set.univ := fun z _ => h₂.1.analyticAt z
  exact (a₁.eqOn_of_preconnected_of_eventuallyEq a₂ isPreconnected_univ (Set.mem_univ 2) hev)
    (Set.mem_univ s)

end ClayBSD
