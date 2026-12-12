# M-CORE — Protocolo de fechamento e certificação matemática global

Adotado em 2026-12-12. Ponto de continuidade: `docs/FINAL_ROOT_RECOVERY_INDEX.json`.
Fila de obrigações: `docs/FINAL_ROOT_RESIDUAL_WORK_QUEUE.json` (14 campos de `ATK.ClosedMathReal.Lacunas`).

## Regra permanente

ENCONTRAR → RECUPERAR → INTEGRAR → DEMONSTRAR → COMPILAR → CERTIFICAR → FECHAR → PUBLICAR → INDEXAR.

Recuperação não é demonstração, compilação não é resolução matemática, publicação não é certificação.
Os estados-alvo (`FINAL_ROOT = VERIFIED`, `OPEN_MATH = FALSE`, `RESIDUAL_OBLIGATIONS = 0`, …) são
condições de aceitação calculadas, nunca valores atribuídos.

## 1. Retomada

Ler o índice mestre e a fila; retomar do último registro; não refazer o que já tem certificado de kernel
na revisão atual; recompilar só o que mudou ou nunca foi compilado; atualizar o índice após cada operação.

## 2. Para cada obrigação

1. Enunciado exato (tipo Lean elaborado).
2. Demonstrações históricas correspondentes.
3. Identidade de tipos e de modelos (modelo genuíno, não paramétrico de brinquedo).
4. Integração do que for compatível.
5. Demonstração das hipóteses residuais.
6. Eliminação de circularidade.
7. Termo de prova incondicional.
8. Kernel Lean (GitHub Actions ou Railway, dentro do limite de custo autorizado).
9. Certificado, se aprovado.
10. Registro no índice.

## 3. Critérios de certificação

Enunciado igual ao original; modelo fiel; nenhum `sorry`, `admit`, `sorryAx` ou axioma além de
`propext`, `Classical.choice`, `Quot.sound` nas dependências transitivas; nenhum modelo vazio ou
trivial; nenhuma hipótese que reproduza a conclusão; nenhuma circularidade; build reproduzível.

## 4. Escala de evidência (vetor)

`o` = 0 desconhecido, 1 encontrado em texto, 2 fonte recuperada, 3 compilado e auditado fora do CI
do repositório (Railway, kernel externo), 4 CI do repositório com auditoria de axiomas.
`FINAL_ROOT` só é calculado como verificado com todas as obrigações em `o` = 4, residual 0,
universo completo e especificação fixa.

## 5. Publicação

Demonstrações, arquivos Lean compiláveis, grafo de dependências, certificados, manifesto de axiomas,
logs de compilação, hashes de arquivos e commits, índice atualizado, instruções de reprodução.

## Estado na adoção (checkpoint)

- Fechadas: 2 de 14.
  - O1 (RH): prova externa `lsernau/grh-lean@72fead10` (Alpöge–Claude), certificada pelo Lean FRO;
    termo `ATK.Termos.RH.exato.mpr riemannHypothesis`; falta compilar `ATK/Terminal/RH.lean` na conta.
  - Mordell–Weil: `ATK.MordellWeilGeral.mordellWeil : ATK.LigacaoBSD.MordellWeil`, build Railway
    `c6eb120` (2026-12-09), axiomas padrão; arquivos da cadeia iguais no `main`.
- Abertas: 12. Produtores O2–O8 (7). Pontes (5): Leray/BKM, modularidade de `E/ℚ`,
  Gross–Zagier–Kolyvagin, Lefschetz (1,1), Osterwalder–Schrader.
- À espera de kernel: `ATK/Terminal/RH.lean`; branch `proof/final-root-spec-20261212`
  (`ATK/FinalRootSpec.lean`); `M-private` (fragmento B8, lemas A3).
- GitHub Actions da conta: `startup_failure` desde 2026-11-25. Rota alternativa: Railway.
- Pin atual (Lean v4.35.0, Mathlib `56a00585`, desde `1277ceb`, 2026-12-08): nenhum build ainda.
  O certificado Railway de Mordell–Weil é do pin anterior (v4.34.1); um build do `main` resolve
  tudo de uma vez: os teoremas do ATK, Mordell–Weil, `Terminal/RH` e, no branch, `FinalRootSpec`.

Nenhum protocolo garante a resolução de conjecturas abertas. Se uma obrigação continuar aberta, o
registro dá o enunciado exato e a execução recomeça dela.
