# Entrega 01/01 — RH: método de Turing no kernel (janela ⇐ sinais de Z + contagem)

Bloqueios ativos: Hodge-B5 BLOQUEADO_COM_MOTIVO (#515). Registro mestre 340 / 2836, terminal 0. 0/11; 0/7.

## [1] Enunciados (`ATK/RHTuringJanela20270101.lean`, portado de clay-riemann-proof/Turing.lean)
- `turing_janela_kernel`: k + 1 pontos em [T₁, T₂] com k trocas de sinal de `hardyZ` (Mathlib) e `#Janela T₁ T₂ ≤ k` ⇒ `NaReta T₁ T₂` (definições do kernel).
- `CertTuring T₁ T₂` (os dois fatos que um log Arb afirma), `naReta_de_cert`, `CadeiaCert`, `cadeia_de_cert`.
- `rh_ate_aq_de_turing`: `RHateSup 3000175332800 → CadeiaCert fronteiras → RHateSup 3000209302471`.

## [2] Hash
`77fff4018243112f6b206db29a78ea13fa5bc1afe7752e1246e2a21aa95aa19e`

## [3] Axiomas
[propext, Classical.choice, Quot.sound].

## [4] Compilação
ce.sh OK; leanchecker 0; ATKExtra rc 0; ciclos `0 []`.

## [5] Tabela
| Teorema | Axiomas | Estado | Bloqueio |
|---|---|---|---|
| turing_janela_kernel | padrão | PROVADO (lógica) | — |
| rh_ate_aq_de_turing | padrão | REDUÇÃO | 44 CertTuring + Platt–Trudgian fora do kernel |

## [6] Conhecido × novo
Novo no kernel: cada janela deixa de ser a hipótese `NaReta` inteira e passa a ser dois fatos numéricos verificáveis (sinais de Z em pontos dados; contagem N(T₂) − N(T₁) ≤ k). `hardyZ` não era usada no ATK antes.

Logs recuperados (clay-riemann-proof/recuperado/resultados-continuacao): 648 registros de faixa, 291 janelas distintas, 636 com `na_reta = N(b) − N(a)` e sem falhas, 12 sem conferência completa. Evidência numérica fora do kernel (FLINT/Arb), não baixa.

## [7] Bloqueio mínimo
Verificar um CertTuring no kernel pede: avaliação intervalar verificada de `hardyZ` em alturas ~3·10¹² e a cota de Turing (ou Backlund/Trudgian) para N(T) formalizada. A Mathlib do pino não tem nenhuma das duas. Sem isso, as 44 janelas e Platt–Trudgian ficam hipóteses; e RH inteira não decorre de nenhuma quantidade finita de janelas.

## Autoauditoria
1 Não. 2 Não. 3 Não. 4 Não (o kernel não usava hardyZ; a lógica é porte do repositório do usuário, não duplicata de módulo do ATK). 5 Não.
