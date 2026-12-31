# PR #504 na convenção do #461 (pino Lean 4.35 / Mathlib 56a0058)

Origem: branch `proof/kummer-selmer-sha-delta-20261230`, cabeça 6cc78f16 (outra frente),
escrita na convenção da integração (f719efe). Convertido com o mesmo método do #506:
nome principal com o sentido clássico, alternativas com sufixo `Q`.

- Arquivos: 667 adicionados (207 `.lean`; 69 deles são cópias históricas em `registro/`,
  mantidas byte a byte iguais à origem e fora da compilação), 3 alterados.
- Módulos do kernel novos: 138 (136 do #504 + `ATK.LEGI.Evolution` e `ATK.LEGI.QuantumCosmic`),
  todos importados por `ATKExtra`.
- Compilação: 329/329 módulos afetados compilam (novos + dependentes); `ATKExtra` compila.
- Ciclos: 0.
- Axiomas: 333 módulos auditados no fecho de importação, 9.482 declarações,
  só `propext`, `Classical.choice`, `Quot.sound`.
- leanchecker: 138/138 módulos novos, código de saída 0.

## Ajustes de convenção (texto do #504 → main)

| Módulo | Ajuste |
| --- | --- |
| BealOddPrimeResidualConsumer20261231 | só `XClassical → X` (variante B) |
| NSAngularPicardStability20261230 | critério de NS já clássico no main; O3 via `EnstrophyAPrioriBound_iff_real` |
| HistoricalPNPProducerReplay20261231 | removida a redeclaração de `ATK.ObligationsClosed.B4` (idêntica à do main); `P_closed_under_red` direto, pois `EmP` é clássica no main |
| Oraculo/FolhasLEGI20261230 | `RH.produtor` (clássico) no campo `rh`; NS O3 e P≠NP pelos transportes do main |
| Oraculo/FolhasLEGIBridge20261230 | as pontes `*_iff_*` do #504 viraram identidade, porque o main já guarda os produtores originais nos campos de `FolhasAbertas` |
| Oraculo/LEGIMathBlocks20261231 | `Lacunas` clássica; `BealConjecture` clássica; `RH.produtor` direto |
| SGD/NativeTransport20261231 | `lacunasTransport` aponta para `Lacunas` (clássica) |

## SGD/NativeTransport20261231

15 declarações (`SGD.Core`: 8; `NativeTransport20261231`: 7). Todas só com axiomas padrão.
São transportes entre formulações (Beal ↔ descida 6-6-2, FolhasLEGI ↔ FolhasAbertas,
FolhasLEGI ↔ Lacunas, FINAL_ROOT real ↔ abertas ∧ pontes). Não servem a nenhuma folha:
nenhuma dá termo de folha, só reescreve onde a folha aparece. Sem baixa.

Nada disto é baixa no registro mestre. FINAL_ROOT clássico 0/7, testemunhas 0/11.
