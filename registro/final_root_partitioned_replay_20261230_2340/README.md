# Replay particionado e testemunhas terminais LEGI-QC
## Execução efetiva
O bloqueio anterior foi isolado no primeiro módulo CookLevinTableau (timeout 360 s, exit 124, cache frio/concorrência). Na execução aquecida com -j1, o mesmo source blob do pin passou com leanchecker. Não houve alteração de enunciado. Dez módulos originais foram reproduzidos; dois consumidores LEGI, inclusive a ponte direta FINAL_ROOT, também. Todas as 12 entradas passaram no replay de reaproveitamento por hash (REPLAY_REUSE.log).

### Plano executável
1. CookLevinTableau isolado.
2. CookLevinReducao → CookLevinGerador.
3. CookLevinNP.
4. ClosedMathReal → FinalRootSpec.
5. TerminalReductionDelta → CadeiaCompleta → TerminalWitnesses.
6. Folhas20261229 e FolhasLEGI20261230.
7. FolhasLEGIBridge20261230: final_root_iff_LEGI.

Cada módulo possui SHA de fonte, artefatos, imports, logs, código de saída e checkpoint. Use o replay_partitioned.py em atk-kernel com Lean 4.35 e o cache Mathlib de pin exato; reutiliza apenas se ambiente, fonte, imports, .olean, .ilean e ambos os códigos de saída coincidirem. Altere --timeout por módulo se necessário; falhas ficam registradas sem fechar a folha. Não há builds externos ou deploys.

### Dependência real Cook-Levin
CookLevinBase → CookLevinTableau → CookLevinReducao → CookLevinGerador (também CookLevinLacos) → CookLevinNP (também AccumulatedTolerance) → ClosedMathReal → FinalRootSpec → CadeiaCompleta → TerminalWitnesses → Folhas20261229. TerminalReductionDelta consome ClosedMathReal. FolhasLEGIBridge consome Folhas20261229 + FolhasLEGI.
Logs de execução aquecida: Tableau ~31 s; Reducao ~7 s; Gerador ~13 s; NP ~12 s; ClosedMathReal ~6 s; FinalRootSpec ~6 s; TerminalReductionDelta ~5 s; CadeiaCompleta ~5 s; TerminalWitnesses ~8 s; Folhas ~13 s. Intervalo de parede observado do início do Tableau ao fim das folhas: ~119 s incluindo pausas/checkers parciais. Durações aproximadas derivadas dos timestamps dos logs; cada replay passou sob o limite individual.

## O que ainda precisa ser habitado
Nenhum enunciado foi substituído por uma hipótese axiomática. Os seguintes são tipos exatos da estrutura ATK.Oraculo.LEGI.FolhasLEGI. As testemunhas não foram construídas universalmente.

| Campo | Tipo de testemunha Lean | Condição matemática restante |
|---|---|---|
| rh | ATK.RiemannConcrete.CompressionUnbounded | Divergência quantitativa da compressão concreta de D_N, para todo limiar real, ou demonstração clássica diretamente transportável. |
| beal | ATK.BealFermatDescent.ExclusaoResidualDescidaQ4ExactLiftSupport | Descartar toda solução primitiva remanescente após descidas e restrições de suporte, incluindo novos ramos de divisibilidade e congruência. |
| nsO3 | ATK.NSSpectralEnergyWindow.MinimalAdaptiveRestartResidual | Entrada angular real para todos dados supercríticos fora dos certificados Picard, adaptação e reinício alcançável. |
| pnp | ATK.Oraculo.LEGI.SATLengthRecordDivergence | Para todo decisor computável do SAT, registro de expoentes de custo diverge; exemplos de máquinas particulares não bastam. |
| bsdB6 | BSD.ponteB6 ATK.BSDRefinada.modeloCompleto | Formalizar e transportar Gross–Zagier–Kolyvagin para toda curva correspondente com posto analítico 0/1. |
| bsdO6 | BSD.produtorO6 ATK.BSDRefinada.modeloCompleto | Igualdade dos postos analítico/algébrico para toda curva de posto analítico ≥2. |
| bsdO7 | ATK.BSDRefinedFiniteResidual.ExactFiniteResidualCoefficientGlobal | Para cada E, Lc e M>0 com todos os ranks residuais por primo nulos (inclusive fora do suporte de M) e a equação exata do coeficiente com fatores finitos de Sha e Tamagawa. |
| hodgeB5 | Hodge.ponteB5 H | Modelo H fiel e casos conhecidos de codimensões extremas, incluindo Lefschetz; dim0 normalizado já fechado. |
| hodgeO5 | Hodge.produtorO5 H | Realização por ciclos algébricos de todas as classes racionais intermediárias no modelo fiel. |
| ymB7 | YM.ponteB7 Y | Reconstrução fiel OS com existência da teoria quântica do modelo e transporte de clustering à lacuna real. |
| ymO8 | YM.produtorO8 Y | Construção não trivial da teoria contínua 4D com axiomas OS e taxa positiva uniforme. |

## Termo consumidor final certificado
ATK.Oraculo.LEGI.final_root_iff_LEGI : Nonempty (FINAL_ROOT (SReal H Y c f pr e)) ↔ c ∧ f ∧ pr ∧ e ∧ FolhasLEGI H Y.
Logo o consumidor e a condição precisa de montagem estão inteiramente demonstrados; construir os quatro metadados reais e onze habitantes matemáticos é uma tarefa separada. A estrutura de tipos não é, por si só, prova de nenhum dos problemas abertos.

Resultado: 0/11 testemunhas terminais, FINAL_ROOT 0/7, 448 pendências oficiais. Nenhuma baixa por replay ou mera equivalência. Todos os testes acima são do núcleo nativo, não do build integral de todo o repositório.
