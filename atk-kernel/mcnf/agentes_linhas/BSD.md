# Linha BSD: L4 / B6 / O6 / O7 (leitura estática; sem Lean; moldes NÃO COMPILADOS)

## 0. O que já existe (não refazer)
- Enunciado do Clay sobre a Mathlib: `ATK/LigacaoBSD.lean:49-62`; unicidade `:65`; `posto_iff` `:111`.
- Mordell–Weil geral (inclui os lemas de descida): `ATK/MordellWeilGeral.lean`; `ATK/LigacaoBSDMW.lean:22-38`.
- Posto 0 para y² = x³ − x, SEM PONTES: continuação `ATK/PonteModularCurva32.lean:580`, `bsd_posto_curva32_completo` `:598`,
  `bsdConjecture_E32` `:607`; listado em `audits/auditoria_axiomas.tsv` como OK com os 3 axiomas padrão.
- Fórmula refinada enunciada: `ATK/BSDRefinada.lean:276`; c_p = 1 para p ≠ 2: `ATK/BSDTamagawaE32.lean:94`.
- Registro desatualizado: o `progress` de B6/O6 em `scripts/obligations.json` ainda diz que em E32 "falta L(E,1) ≠ 0"
  (`pontes_E32_iff`, `BSDRefinada.lean:339`). Isso já está provado, e não achei corolário ligando os dois teoremas.
- Continuação analítica para E/ℚ geral é modularidade (BCDT): não é um passo terminável agora.

## 1. Fidelidade: valores-lixo
(a) `postoAnalitico` (`LigacaoBSD.lean:98-100`): sem continuação, vale posto+1.
- `BSDRank` continua fiel: a igualdade falha sem continuação.
- A divisão B6/O6 NÃO é fiel. Com posto ≥ 1 sem continuação, o lixo é ≥ 2, logo `RankOpen` exige continuação.
  Portanto O6 ("posto analítico ≥ 2", OPEN_MATH) contém modularidade (teorema publicado) para toda curva de posto ≥ 1.
  Com posto 0, o lixo é 1, e `GrossZagierKolyvagin` contém a modularidade (a referência de B6 já cita BCDT; a de O6 não).
(b) `toNat` da ordem: se F ≡ 0, ordem ⊤ vira 0. `Mathlib.LSeries` é `tsum` (0 quando não somável). `ordem_ne_top`
  (`LigacaoBSDTestes.lean:77`) exige somabilidade em algum ponto, que só achei provada para E32. Ver passo 1.
(c) Em `FormulaRefinada` há defaults sem lema geral que os exclua (busca por grep em ATK/):
- `periodo` = 0 sem modelo minimal global (`BSDInvariantes.lean:97`); invariância do `choose` só afirmada em docstring;
  `periodoModelo` (`:85`) é integral de Bochner (0 se não integrável) e a integrabilidade não está provada.
- `reguladorN` = 0 sem base (`:393`); não achei existência de base nem independência do det para posto geral.
- `tamagawa` é `finprod` (`BSDRefinada.lean:106`): vale 1 se o suporte for infinito; `index` vale 0 se infinito.
Não são contradições (matematicamente os defaults não ocorrem), mas a fidelidade da parte refinada não está certificada.

## 2. Passos propostos

### Passo 1 (recomendado): a série L de TODA curva converge em Re s > 3, por cota trivial (sem Hasse)
```lean
-- NÃO COMPILADO
theorem cota_trivial (W : WeierstrassCurve ℚ) (n : ℕ) : |W.LFunction n| ≤ (n : ℤ) ^ 2
theorem somavel (W : WeierstrassCurve ℚ) {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable (ATK.LigacaoBSDTestes.coef W) s
theorem ordem_finita_incond {W : WeierstrassCurve ℚ} {F : ℂ → ℂ}
    (hF : ATK.LigacaoBSD.Continuacao W F) : analyticOrderAt F 1 ≠ ⊤
theorem modularidade_iff_existencia : ATK.LigacaoBSD.Modularidade ↔
    ∀ W : WeierstrassCurve ℚ, W.IsElliptic → ∃ F, ATK.LigacaoBSD.Continuacao W F
```
Prova: 1 ≤ #Ē(𝔽_p) ≤ 2p+1 dá |a_p| ≤ p em redução boa; a recursão dá |a_{p^k}| ≤ (2p)^k ≤ p^{2k};
redução má tem coeficientes em {0, ±1}; multiplicatividade dá |a_n| ≤ n².
Dependências: `lfun_pot` (`PonteFatoresCurva32.lean:173`, já para W geral), `card_residuo` (`:95`),
`coef_inv_quad` (`:40`), `lfun_mult` (`PonteCoefCurva32.lean:184`), `ordem_ne_top`; modelo de montagem em `cota_inteira` (`:200`).
Conferir antes se a Mathlib v4.34.1 já tem a somabilidade (não há Mathlib nesta máquina).
Fonte: Silverman, AEC, C.16 (convergência; lá com Hasse, Re s > 3/2).
Reduz de fato: remove o lixo (b) e a cláusula ≠ ⊤ de `Modularidade`. NÃO fecha L4, B6, O6 nem O7.

### Passo 2: separar a modularidade de O6/B6 e registrar E32
```lean
-- NÃO COMPILADO   (M := ATK.BSDRefinada.modeloCompleto)
theorem rankOpen_exige_continuacao (h : ATK.Conditional.BSD.RankOpen M) (E : ATK.LigacaoBSD.CurvaQ)
    (hr : 1 ≤ M.rank E) : ∃ F, ATK.LigacaoBSD.Continuacao E.1 F
def RankOpenFiel : Prop := ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ F,
  ATK.LigacaoBSD.Continuacao E F → 2 ≤ analyticOrderAt F 1 → analyticOrderAt F 1 = ATK.LigacaoBSD.postoMW E
theorem rankOpen_iff_fiel (hMod : ATK.LigacaoBSD.Modularidade) :
    ATK.Conditional.BSD.RankOpen M ↔ RankOpenFiel
theorem analyticRank_E32 : M.analyticRank ⟨ATK.L4Base.E32, ATK.L4Base.E32_eliptica⟩ = 0
theorem formula_E32_reduzida : ATK.BSDRefinada.FormulaRefinada ATK.L4Base.E32 ↔
  Finite (ATK.BSDRefinada.sha ATK.L4Base.E32) ∧ ATK.PonteModularCurva32.Lcurva32 1 =
    ((ATK.BSDInvariantes.periodo ATK.L4Base.E32 * ATK.BSDRefinada.tamagawa ATK.L4Base.E32 *
      Nat.card (ATK.BSDRefinada.sha ATK.L4Base.E32) / 16 : ℝ) : ℂ)
```
Dependências: `bsdConjecture_E32`, `formula_E32_iff_of_ne_zero` (`BSDRefinada.lean:326`), `posto_finito`.
Reduz de fato: só fidelidade e contabilidade (curto). Não prova nada novo de O6; E32 é uma instância, não a obrigação.

### Passo 3: c₂ = 2 em y² = x³ − x (logo ∏c_p = 2)
```lean
-- NÃO COMPILADO
theorem tamagawa_E32_dois : ATK.BSDRefinada.tamagawa ATK.L4Base.E32 = 2
```
Fonte: algoritmo de Tate (Silverman, Advanced Topics, IV.9), tipo III; LMFDB 32.a (conferir o rótulo; não consultei).
Dependências: `tamagawa_E32` (`BSDTamagawaE32.lean:103`), `nao_boa_dois` (`PonteFatoresCurva32.lean:435`).
Trabalho: a Mathlib escolhe o modelo minimal por `choose`; é preciso mostrar que a mudança é integral em 2
(v(Δ)=6<12) e que E⁰ tem índice 2 (redução singular em (1,0); o ponto racional (1,0) não está em E⁰).
Reduz de fato: um dos três números que faltam na fórmula de E32. Dificuldade média.

## 3. O que NÃO é terminável agora
- A fórmula refinada de E32 (item F1.4 de `ATAQUE.md:34`: "Ω, c₂, Ш[2] = 0"): isso não basta.
  `FormulaRefinada` exige `Finite (sha E32)`, e Ш[2] = 0 só mata a parte 2-primária.
  A finitude vem de Rubin 1987 / Kolyvagin (não formalizados). Faltam ainda Ω e a identidade de L(E,1).
- B6 (Gross–Zagier–Kolyvagin) geral, O6 e O7: sem passo terminal identificado.
