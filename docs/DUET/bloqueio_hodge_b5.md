# Bloqueio Hodge B5 — Rodada 2

- **ID / folha:** Hodge-B5 (`Termos.Hodge.ponteB5 H = KnownCases H`)
- **Estado:** BLOQUEADO_COM_MOTIVO (≠ INDETERMINADO: não se tenta de novo até a condição de reabertura)
- **Motivo:** o Mathlib do pino (Lean 4.35.0 / Mathlib 56a00585) não tem cohomologia de variedades complexas
  (X(ℂ) analítico a partir do esquema, H^*(−,ℚ) com produto e dualidade de Poincaré), nem decomposição de
  Hodge, nem mapa de classe de ciclo. Existem só `AlgebraicGeometry.AlgebraicCycle` (grupo livre de ciclos),
  `singularHomologyFunctor` e os morfismos `Smooth`/`Proper`.
- **Veto:** montar um `HodgeModel` sem esses objetos = axioma disfarçado.
- **Evidência:**
  - `docs/DUET/ENTREGA_20261231_HODGE_B5_BLOQUEIO.md` (commit 0539f7dd1, PR #514), SHA-256
    1d4484f3c9176a9b83229297cd6b4df7809736d1030d0a7a98e66dd8e8121899;
  - `atk-kernel/ATK/PonteHodgeRestante.lean`, SHA-256 67c733b883a8fa45b7daf98b8fb38d1cc9051c09b16ab86bb908a17f2764b1c3;
  - `atk-kernel/ATK/HodgeB5TransportAdapter.lean`, SHA-256 3e9de8f066160cc5f8f9029542616d67b3989a7671a10e9ba0205f82f2d7dc23.
- **Data:** 2026-12-31 (Rodada DUET 2).
- **Condição de reabertura:** [(1) o Mathlib do pino ganha essa cohomologia e a decomposição de Hodge, com
  versão, commit e hash, OU (2) um modelo fiel alternativo é provado sem axioma disfarçado] E (3) uma
  auditoria confirma que o modelo não usa a conclusão como premissa.
- **Tentativas sem a condição:** TENTATIVA_BLOQUEADA, descartadas.
- **Próxima folha:** BSD O7/Ш (esqueleto em `atk-kernel/ATK/BSDO7Esqueleto20261231.lean`, PR #514).
- **Registro:** 398 pendências intactas; nenhuma baixa.
