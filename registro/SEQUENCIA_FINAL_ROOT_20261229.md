# Sequência exata até FINAL_ROOT segundo o kernel (29/12/2026)

Sequência exata, na ordem em que o kernel consome, do que falta para habitar FINAL_ROOT pela rota ATK.TerminalWitnesses.terminal. Cada item é um tipo Lean: fecha com um termo do tipo (prova) ou do seu negado (refutação; para as testemunhas, os teoremas *_esvazia de CadeiaCompleta mostram que a refutação esvazia FINAL_ROOT).

**Guarda de vacuidade.** ResidualFrontierRotas.terminalWitness_nonempty prova, por terceiro excluído, que TerminalWitness P é habitado para toda P. Por isso uma testemunha só conta com termo explícito (prova ou refutação construída), nunca por Classical.choice.

## Passo 1: Fidelidade dos modelos

| Item | Tipo Lean | Estado | Observação |
|---|---|---|---|
| `F_H` | `um H : HodgeModel genuíno (Nonempty HodgeModel fiel) com HodgeConjecture H ↔ enunciado clássico` | PARAMETER_UNRESOLVED |  |
| `F_Y` | `um Y : YMModel genuíno com ClayYM Y ↔ enunciado de Jaffe–Witten` | PARAMETER_UNRESOLVED |  |
| `F_S` | `c, f, pr, e de SReal H Y c f pr e fixados como as proposições de completude, fidelidade, proveniência e validação do índice` | PARAMETER_UNRESOLVED | são proposições livres; com True o requisito some. NOVO nesta sequência |

## Passo 2: Hipóteses da montagem final

| Item | Tipo Lean | Estado | Observação |
|---|---|---|---|
| `hE` | `ATK.PonteNS.EnstrofiaGlobal : toda solução global é solução local em cada [0,T]` | PROOF_REQUIRED | hipótese de final_root_iff_sem_obstrucoes sem prova no kernel. NOVO nesta sequência |
| `hC` | `ATK.ResiduoYM.OSConverse Y : teoria quântica com lacuna Δ ⇒ medida OS com clustering Δ` | PROOF_REQUIRED | recíproca de Osterwalder–Schrader; hipótese de final_root_iff_sem_obstrucoes sem prova. NOVO nesta sequência; depende de F_Y |

## Passo 3: Pontes (ATK.CadeiaCompleta.Pontes H Y)

| Item | Tipo Lean | Estado | Observação |
|---|---|---|---|
| `modularidade` | `ATK.LigacaoBSD.Modularidade` | PROOF_REQUIRED |  |
| `bsdB6` | `Termos.BSD.ponteB6 modeloCompleto (GrossZagierKolyvagin)` | PROOF_REQUIRED |  |
| `hodgeB5` | `Termos.Hodge.ponteB5 H (KnownCases)` | PROOF_REQUIRED | depende de F_H |
| `ymB7` | `Termos.YM.ponteB7 Y (OSReconstruction)` | PROOF_REQUIRED | depende de F_Y |

## Passo 4: Testemunhas finais (ATK.TerminalWitnesses.Witnesses H Y)

| Item | Tipo Lean | Estado | Observação |
|---|---|---|---|
| `rh` | `IsEmpty ATK.ForaDaLinha.ZeroFora` | OPEN_MATH | refuta: um zero não trivial com Re ≠ 1/2 (zero_fora_esvazia) |
| `beal` | `∀ a b c x y z, ¬ Obstrucoes.ObstrucaoBeal a b c x y z` | OPEN_MATH | refuta: uma sêxtupla coprima com aˣ+bʸ=cᶻ, x,y,z>2 (beal_esvazia) |
| `ns` | `¬ CadeiaCompleta.ObstrucaoNS` | OPEN_MATH | refuta: ν>0 e u₀ de Schwartz com div u₀ = 0 sem solução global (ns_esvazia) |
| `pnp` | `¬ CadeiaCompleta.ObstrucaoPNP (SAT ∉ P em modeloPNP)` | OPEN_MATH | refuta: SAT ∈ P em modeloPNP (pnp_esvazia) |
| `bsd` | `¬ Obstrucoes.ObstrucaoBSD modeloCompleto` | OPEN_MATH | refuta: uma curva com posto ≠ posto analítico ou fórmula refinada falsa (bsd_esvazia); depende de modularidade, para valer como BSD clássico |
| `hodge` | `¬ Obstrucoes.ObstrucaoHodge H` | OPEN_MATH | refuta: uma classe de Hodge não algébrica em H (hodge_esvazia); depende de F_H |
| `ym` | `¬ Obstrucoes.ObstrucaoYM Y` | OPEN_MATH | refuta: uma obstrução em Y; depende de F_Y |

## Passo 5: Montagem

| Item | Tipo Lean | Estado | Observação |
|---|---|---|---|
| `terminal` | `ATK.TerminalWitnesses.terminal hE hC hc hf hp he (p : Pontes H Y) (w : Witnesses H Y) : Nonempty (FINAL_ROOT (SReal H Y c f pr e))` | VERIFICATION_REQUIRED | TerminalWitnesses e CadeiaCompleta são órfãos e nunca compilaram; estão na rodada de cobertura de 29/12 (mcore-lean-audit, commit e801ec7) |

## Novos nesta sequência

`F_S`, `hE` e `hC` não constavam em nenhuma lista: são hipóteses da montagem final (`final_root_iff_sem_obstrucoes`), fora dos 14 campos de `Lacunas`.
