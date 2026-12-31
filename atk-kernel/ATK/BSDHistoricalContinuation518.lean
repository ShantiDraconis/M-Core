import ATK.BSDContinuationSummability20261231
/-! Verbatim historical statement and consumer declarations. Replaced only imports for native Lean replay; original mathematical types unchanged. Source blobs 5559dd29200034645f0c5d7c24adb2f2db0dc81e, 7dad5befdf05cc31e231955c65038b063d2b5699, 480b145761e6708ef71b1bfeb021b0e2590cb3f5. -/

/-!
# ATK — Birch e Swinnerton-Dyer: alvo exato e ponte condicional (formato da ponte NS)

**Mudança de estado.** A Mathlib v4.34.1 define a função L de uma curva de Weierstrass sobre um
corpo de números, com os fatores locais corretos em todo primo (bom, multiplicativo
cindido/não cindido, aditivo — via modelo minimal): `WeierstrassCurve.LFunction` e
`WeierstrassCurve.LSeries` (`Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.lean`). Com isso a
forma oficial do Clay (Wiles: `L(E,s) = c(s−1)^r + …`, `c ≠ 0`, `r = posto E(ℚ)`) **passa a ser
enunciável**: `BSDRankQ` abaixo.

* **Alvo exato** `BSDRankQ`: para toda curva elíptica `E/ℚ` existe `L` inteira que coincide com a
  série L de `E` em `Re s > 3/2` e cuja ordem de anulação em `s = 1` é finita e igual ao posto
  (`Module.rank ℤ E(ℚ)`).
* **Hipótese H** = `AnalyticContinuation ∧ RankEquality`:
  - `AnalyticContinuation` — existência da continuação inteira: **teorema publicado e aceito**
    (modularidade: Wiles, Taylor–Wiles, Breuil–Conrad–Diamond–Taylor), ainda **não formalizado**.
    É o análogo exato da situação NS: hipótese com prova externa, fora do kernel;
  - `RankEquality` — ordem = posto: o **conteúdo aberto** (conhecido para ordem analítica ≤ 1 por
    Gross–Zagier e Kolyvagin; aberto em geral).
* **Ponte**: `bsd_of_H : H_BSD → BSDRankQ`.

Bem-posto: `continuation_unique` — a continuação, se existe, é única (princípio da identidade);
logo `BSDRankQ` não escolhe `L` livremente. A estrutura `BSDClosure` do programa
(`imports/lean/MCore/Material/Closure.lean`), com os parâmetros fixados em `H_BSD`, alimenta a
mesma ponte (`bsd_of_material`).
-/

noncomputable section

namespace ATK.BSDBridge

open Complex Filter Topology

/-- **Alvo exato** (forma oficial do Clay, parte do posto). -/
def BSDRankQ : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      ∃ r : ℕ, analyticOrderAt L 1 = r ∧ Module.rank ℤ E.toAffine.Point = r

/-- H1 — continuação inteira da série L (modularidade; publicada, não formalizada). -/
def AnalyticContinuation : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- H2 — igualdade entre ordem de anulação em `s = 1` e posto (conteúdo aberto). -/
def RankEquality : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ), Differentiable ℂ L →
    (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
      ∃ r : ℕ, analyticOrderAt L 1 = r ∧ Module.rank ℤ E.toAffine.Point = r

/-- **Hipótese H**. -/
def H_BSD : Prop := AnalyticContinuation ∧ RankEquality

/-- **Ponte certificada** `H → alvo exato`. -/
theorem bsd_of_H (h : H_BSD) : BSDRankQ := by
  obtain ⟨hC, hR⟩ := h
  intro E _
  obtain ⟨L, hL, hagree⟩ := hC E
  exact ⟨L, hL, hagree, hR E L hL hagree⟩

/-- O alvo implica H1 (a continuação faz parte do enunciado oficial). -/
theorem continuation_of_bsd (h : BSDRankQ) : AnalyticContinuation := by
  intro E _
  obtain ⟨L, hL, hagree, -⟩ := h E
  exact ⟨L, hL, hagree⟩

/-- **Bem-posto**: duas funções inteiras que coincidem com a série L em `Re s > 3/2` são iguais. -/
theorem continuation_unique {E : WeierstrassCurve ℚ} {L₁ L₂ : ℂ → ℂ}
    (h₁ : Differentiable ℂ L₁) (h₂ : Differentiable ℂ L₂)
    (a₁ : ∀ s : ℂ, 3 / 2 < s.re → L₁ s = E.LSeries s)
    (a₂ : ∀ s : ℂ, 3 / 2 < s.re → L₂ s = E.LSeries s) : L₁ = L₂ := by
  have hU : {s : ℂ | 3 / 2 < s.re} ∈ 𝓝 (2 : ℂ) := by
    apply IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
    show (3 / 2 : ℝ) < (2 : ℂ).re
    norm_num
  have hev : L₁ =ᶠ[𝓝 (2 : ℂ)] L₂ := by
    filter_upwards [hU] with s hs
    rw [a₁ s hs, a₂ s hs]
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h₁.analyticAt z)
    (fun z _ => h₂.analyticAt z) hev

/-- Com a continuação (H1), H2 é exatamente o que falta: `BSDRankQ ↔ RankEquality`. -/
theorem bsd_iff_rankEquality (hC : AnalyticContinuation) : BSDRankQ ↔ RankEquality := by
  constructor
  · intro h E _ L hL hagree
    obtain ⟨L', hL', hagree', hr⟩ := h E
    have hLL : L' = L := continuation_unique hL' hL hagree' hagree
    rw [← hLL]
    exact hr
  · intro hR
    exact bsd_of_H ⟨hC, hR⟩

/-- Cópia verbatim de `MCore.Material.BSDClosure` / `MaterialBSDProducer`. -/
structure BSDClosure (RankResidual Torsion Quotient : Prop) where
  rankResidual : RankResidual
  torsionPositive : Torsion
  quotientIdentity : Quotient

def MaterialBSDProducer (RankResidual Torsion Quotient : Prop) : Prop :=
  Nonempty (BSDClosure RankResidual Torsion Quotient)

/-- A estrutura do programa, com o primeiro parâmetro fixado em `H_BSD`, alimenta a ponte. -/
theorem bsd_of_material {T Q : Prop} (h : MaterialBSDProducer H_BSD T Q) : BSDRankQ := by
  obtain ⟨c⟩ := h
  exact bsd_of_H c.rankResidual

end ATK.BSDBridge

end

#print axioms ATK.BSDBridge.bsd_of_H
#print axioms ATK.BSDBridge.continuation_of_bsd
#print axioms ATK.BSDBridge.continuation_unique
#print axioms ATK.BSDBridge.bsd_iff_rankEquality
#print axioms ATK.BSDBridge.bsd_of_material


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


/-!
# Decomposição do enunciado fixado: continuação, posto analítico ≤ 1, posto analítico ≥ 2

Os três `Prop` abaixo são escritos sobre os objetos do enunciado fixado (`ClayBSD.IsContinuation`,
`ClayBSD.algebraicRank`, `analyticOrderAt`). Provado aqui, sem hipóteses:

* `conjecture_iff`: `ClayBSD.Conjecture ↔ ContinuationExists ∧ LowRankTheorem ∧ RankOpenQ`;
* `conjecture_iff_rankOpen`: **condicional** a `ContinuationExists` e `LowRankTheorem` (teoremas
  publicados, ver as docstrings; não estão na Mathlib), `ClayBSD.Conjecture ↔ RankOpenQ`.

Ou seja: módulo os resultados publicados citados, o que falta para o enunciado fixado é
exatamente `RankOpenQ` (posto analítico ≥ 2), que é **aberto**. Nada aqui prova `RankOpenQ`.

A fidelidade de `ContinuationExists` e `LowRankTheorem` aos teoremas publicados depende de
`WeierstrassCurve.LFunction` (Mathlib) ser a função L clássica, a mesma suposição que o
enunciado fixado faz.

Origem: a forma `GrossZagierKolyvagin → RankOpenQ → BSDRankQ` vem de
`ATK/Conditional/BSD.lean` (ATK kernel, espelho público, M-Core commit `390e378`), lá sobre um
modelo paramétrico `BSDModel`; aqui é reescrita sobre o enunciado fixado.
-/

namespace ClayBSDProof.RankDecomposition

/-- **Resultado externo publicado — existência da continuação.** Toda `E/ℚ` é modular
(A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. 141 (1995) 443–551,
https://doi.org/10.2307/2118559; R. Taylor e A. Wiles, Ann. of Math. 141 (1995) 553–572,
https://doi.org/10.2307/2118560; C. Breuil, B. Conrad, F. Diamond e R. Taylor, *On the
modularity of elliptic curves over ℚ*, J. Amer. Math. Soc. 14 (2001) 843–939,
https://doi.org/10.1090/S0894-0347-01-00370-8), logo `L(E, s)` é a função L de uma newform de
peso 2 e tem continuação inteira (Hecke); a convergência absoluta em `Re s > 3/2` vem da cota de
Hasse (H. Hasse, J. Reine Angew. Math. 175, 1936). Não está na Mathlib. -/
def ContinuationExists : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, ClayBSD.IsContinuation E L

/-- **Resultado externo publicado — posto analítico ≤ 1.** Se `ord_{s=1} L(E, s) ≤ 1`, então o
posto de `E(ℚ)` é igual a ele: B. Gross e D. Zagier, *Heegner points and derivatives of L-series*,
Invent. Math. 84 (1986) 225–320, https://doi.org/10.1007/BF01388809; V. A. Kolyvagin, *Euler
systems*, The Grothendieck Festschrift II (Birkhäuser, 1990), reimpresso em Modern Birkhäuser
Classics (2007), https://doi.org/10.1007/978-0-8176-4575-5_11; com o corpo quadrático auxiliar
dado por D. Bump, S. Friedberg e J. Hoffstein, *Nonvanishing theorems for L-functions of
modular forms and their derivatives*, Invent. Math. 102 (1990) 543–618, e por M. R. Murty e
V. K. Murty, *Mean values of derivatives of modular L-series*, Ann. of Math. 133 (1991)
447–475; e a modularidade (BCDT 2001, acima) para toda
`E/ℚ`. Não está na Mathlib. -/
def LowRankTheorem : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ), ClayBSD.IsContinuation E L →
    analyticOrderAt L 1 ≤ 1 → (analyticOrderAt L 1 : Cardinal) = ClayBSD.algebraicRank E

/-- **Aberto**: a parte do posto de BSD para posto analítico `≥ 2`. Não há teorema geral nesse
caso. -/
def RankOpenQ : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ), ClayBSD.IsContinuation E L →
    2 ≤ analyticOrderAt L 1 → (analyticOrderAt L 1 : Cardinal) = ClayBSD.algebraicRank E

/-- Sob o enunciado fixado, toda continuação tem ordem igual ao posto. -/
theorem order_eq_of_conjecture (h : ClayBSD.Conjecture) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {L : ℂ → ℂ} (hL : ClayBSD.IsContinuation E L) :
    (analyticOrderAt L 1 : Cardinal) = ClayBSD.algebraicRank E := by
  obtain ⟨L', hL', hord⟩ := h E
  rw [ClayBSD.continuation_unique E hL hL']
  exact hord

/-- **Decomposição exata** (sem hipóteses): o enunciado fixado é a conjunção da existência da
continuação, do caso de posto analítico `≤ 1` e do caso de posto analítico `≥ 2`. -/
theorem conjecture_iff :
    ClayBSD.Conjecture ↔ ContinuationExists ∧ LowRankTheorem ∧ RankOpenQ := by
  constructor
  · intro h
    refine ⟨fun E _ => ?_, fun E _ L hL _ => order_eq_of_conjecture h E hL,
      fun E _ L hL _ => order_eq_of_conjecture h E hL⟩
    obtain ⟨L, hL, -⟩ := h E
    exact ⟨L, hL⟩
  · rintro ⟨hC, hLow, hOpen⟩ E _
    obtain ⟨L, hL⟩ := hC E
    refine ⟨L, hL, ?_⟩
    by_cases h1 : analyticOrderAt L 1 ≤ 1
    · exact hLow E L hL h1
    · have h2 : (1 : ℕ∞) + 1 ≤ analyticOrderAt L 1 := Order.add_one_le_of_lt (not_le.mp h1)
      exact hOpen E L hL (by simpa [one_add_one_eq_two] using h2)

/-- **Condicional a resultados publicados** (`ContinuationExists`: Wiles, Taylor–Wiles, BCDT;
`LowRankTheorem`: Gross–Zagier, Kolyvagin): o enunciado fixado equivale a `RankOpenQ`. -/
theorem conjecture_iff_rankOpen (hC : ContinuationExists) (hLow : LowRankTheorem) :
    ClayBSD.Conjecture ↔ RankOpenQ :=
  conjecture_iff.trans ⟨fun h => h.2.2, fun h => ⟨hC, hLow, h⟩⟩

end ClayBSDProof.RankDecomposition

namespace ATK.BSDHistoricalContinuation518

theorem continuation_of_refined
    (h : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto) :
    ATK.BSDBridge.AnalyticContinuation := by
  intro E hE
  obtain ⟨L,hL,_⟩ := ATK.BSDContinuationBound.modularidade_of_refined h E hE
  exact ⟨L,hL⟩

theorem clay_continuation_of_weak
    (h : ATK.BSDBridge.AnalyticContinuation) : ClayBSDProof.RankDecomposition.ContinuationExists := by
  intro E hE
  obtain ⟨L,hL,ha⟩ := h E
  have hC : ATK.LigacaoBSD.Continuacao E L := ⟨hL,ha⟩
  exact ⟨L,hL,fun s hs => ⟨ATK.BSDContinuationSummability.summable_of_continuation hC hs,ha s hs⟩⟩

theorem weak_continuation_of_clay
    (h : ClayBSDProof.RankDecomposition.ContinuationExists) : ATK.BSDBridge.AnalyticContinuation := by
  intro E hE
  obtain ⟨L,hL⟩ := h E
  exact ⟨L,hL.1,fun s hs => (hL.2 s hs).2⟩

theorem continuation_exact_equivalence :
    ATK.BSDBridge.AnalyticContinuation ↔ ClayBSDProof.RankDecomposition.ContinuationExists :=
  ⟨clay_continuation_of_weak,weak_continuation_of_clay⟩

theorem clay_continuation_of_refined
    (h : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto) :
    ClayBSDProof.RankDecomposition.ContinuationExists :=
  clay_continuation_of_weak (continuation_of_refined h)

theorem original_1146_replay
    (h : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto) :
    ATK.BSDBridge.BSDRankQ ↔ ATK.BSDBridge.RankEquality :=
  ATK.BSDBridge.bsd_iff_rankEquality (continuation_of_refined h)

theorem original_2112_replay
    (h : ATK.Conditional.BSD.RefinedOpen ATK.BSDRefinada.modeloCompleto)
    (hLow : ClayBSDProof.RankDecomposition.LowRankTheorem) :
    ClayBSD.Conjecture ↔ ClayBSDProof.RankDecomposition.RankOpenQ :=
  ClayBSDProof.RankDecomposition.conjecture_iff_rankOpen (clay_continuation_of_refined h) hLow

#print axioms continuation_of_refined
#print axioms continuation_exact_equivalence
#print axioms clay_continuation_of_refined
#print axioms original_1146_replay
#print axioms original_2112_replay
end ATK.BSDHistoricalContinuation518
