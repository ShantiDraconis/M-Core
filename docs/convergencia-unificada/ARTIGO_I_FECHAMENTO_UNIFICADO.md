# Prova e refutação numa só estrutura: estados de convergência, coexistência e o certificado terminal do M-Core

*Rascunho técnico, 21/12/2026. Conteúdo para os artigos em PDF; não publicado.*

## Resumo

Descrevemos a camada de fechamento do M-Core formalizada em Lean 4 / Mathlib nos módulos
`ATK.ConvergenceLedger`, `ATK.UnifiedObligations`, `ATK.Coexistence`, `ATK.FinalCertificate`,
`ATK.ZeroDeviation` e `ATK.RHEnergyAlgebra`. Ela organiza cada obrigação aberta de modo que o
desenvolvimento da prova e o da refutação fiquem no mesmo objeto, com quatro garantias
verificadas pelo kernel: (i) o estado observado `CONVERGING` nunca implica fechamento;
(ii) prova e refutação de um mesmo enunciado nunca fecham juntas no kernel clássico
(Exclusividade); (iii) na camada de quatro valores (FDE) as duas polaridades coexistem sem
explosão; (iv) o certificado terminal exige o lado de cada obrigação como literal que o kernel
reduz, o que impede o fechamento vazio por `Classical.em`. **Nenhum dos sete problemas é
resolvido por este trabalho.**

## 1. Estados

`ObState` tem nove construtores, sem NULL: `OPEN_MATH`, `PARAMETER_UNRESOLVED`,
`WITNESS_REQUIRED`, `PROOF_REQUIRED`, `VERIFICATION_REQUIRED`, `REFUTED`, `VERIFIED`,
`CLOSED_MATH` e o novo `CONVERGING`. O registro `Ledger P` carrega uma evidência cujo tipo depende
do estado (`Evidence P s`): `CLOSED_MATH` e `VERIFIED` carregam `P`, `REFUTED` carrega `¬P`,
`CONVERGING` carrega dados observados (sequência, alvo, `N` verificado, cotas racionais,
histórico, lado para o qual aponta).

**Teorema (`converging_never_closes`).** Existe um registro `CONVERGING` para `False`, e nenhum
registro de `False` está em `CLOSED_MATH` ou `VERIFIED`. As únicas saídas de `CONVERGING` são
`promote` (exige um termo de `P`) e `refute` (exige um termo de `¬P`).

## 2. A rota unificada por convergência

`UnifiedRoute P` reúne uma sequência `a : ℕ → ℝ`, um limite `L` com `Tendsto a atTop (𝓝 L)`
provado, um ponto exato `t` e as duas pontes `L = t → P` e `L ≠ t → ¬P`. Dela saem
`P ⟺ L = t`, o ramo de prova por compressão (`t ≤ a N ≤ u N → t`) e o ramo de refutação por
margem (`a N ≥ t + ε`). A obrigação fica reduzida ao valor de um número.

`PiOneRoute P` cobre enunciados `P ⟺ ∀ B, Q B` com `Q` antítona: a refutação é uma testemunha
finita, e o indicador de `Q B` converge (provado) para `1` se `P` e para `0` se `¬P`.

`Frontier P` é o formato pedido para o certificado: `∀ θ, (θ ∈ R → P θ) ∧ (θ ∉ R → ¬P θ)`;
com `R` decidível cada `θ` recebe um lado computável.

## 3. Conflito e coexistência

O operador de conflito (`ATK.ConflictResolution`, já na main, commit c5fa8cb) dá
`(A → P) ∧ (B → ¬P) ⊢ ¬(A ∧ B)` e a versão com contexto comum
`C ∧ R → P, C ∧ S → ¬P, C ⊢ ¬(R ∧ S)`. Por cima dele (`ATK.Coexistence`): simetria,
transferência por implicação e por equivalência, composição, fronteira de regiões disjuntas,
resíduo como nova obrigação, e o detector de inconsistência (as duas hipóteses incondicionais
derivam `False`, o que nunca é fechamento de `P`).

O objeto unificado segue a forma proposta pelo titular,
`UnifiedTheorem (C, Positive, Negative, Relation)`, com `Positive` e `Negative` derivações
contextualizadas e `Relation` = mesmo contexto comum com testemunha. O teorema
`residuo_incompativel` é a coexistência fundamentada: o objeto é habitável sem inconsistência e
produz `¬(H⁺ ∧ H⁻)`.

`FINAL_ROOT_MATH(S) := ∏ᵢ (D⁺ᵢ ⊕ D⁻ᵢ)` é genérico sobre qualquer família `P : ι → Prop`, com as
hipóteses residuais fixadas na especificação. Hoje está habitado nas duas linhas com
desenvolvimentos no kernel (RH, Beal), em `finalRootMathParcial`. A passagem para o clássico
(`math_to_classical`) exige decidir cada resíduo com lado literal. A correspondência
`FINAL_ROOT_MATH ↔ FINAL_ROOT` está registrada como **obrigação** (`Correspondencia`), não como
teorema. Habitar `FINAL_ROOT_MATH` **não resolve** os enunciados clássicos de Clay.

## 4. Quatro valores sem explosão

Imersão profunda: fórmulas `Fml`, valores `V4 = (t, f)` com (0,0) indeterminado, (1,0) prova,
(0,1) refutação, (1,1) ambos; semântica de Belnap–Dunn; consequência por preservação de `t`.
**Teoremas:** `no_explosion` (`p, ¬p ⊭ q`) e `terminal_nontrivial` (a teoria terminal formada
pelos ramos certificados, inclusive com os dois ramos de uma linha, não acarreta um átomo novo).
O fechamento nessa lógica vale **nessa lógica**; a lei de Exclusividade impede transportar (1,1)
para o fechamento clássico.

## 5. O certificado terminal e a guarda contra fechamento vazio

Em Lean clássico, `P ∨ ¬P`, `PSum P (¬P)`, `Σ b, if b then P else ¬P` e
`ATK.ClosureLinks.Outcome P` são habitados para **toda** `P` (`outcome_trivial_classically`,
`w7_trivial_classically`, `classical_spec_trivial`). A auditoria de axiomas não separa esse
caso, porque `Classical.choice` aparece em quase toda a Mathlib. A guarda adotada é outra: o lado
de cada linha tem de ser um literal que o kernel reduz. O teste `lado_classico_rejeitado`
verifica que `classicalSide P = .prova` **não** fecha por `rfl`.

`TerminalCertificate P` (lado + fechamento por linha) produz `w : FINAL_ROOT` e
`w₇ : ∏ᵢ (Pᵢ ⊔ ¬Pᵢ)` (`testemunhas`). Estado em 21/12/2026: nenhuma linha certificada; valor FDE
de "FINAL_ROOT habitado" igual a (0,0) (`valor_final_root`).

## 6. O que fica aberto

O valor de `D_∞` (RH), as caixas de Beal para todo `B`, a desigualdade diferencial de NS no
modelo genuíno, cotas superpolinomiais (P vs NP), as ligações L3/L5 (Hodge, Yang–Mills) e o lado
analítico de BSD. Ver o artigo II, obrigação por obrigação.
