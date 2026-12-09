# Lemas dos produtores — estado e juízo calculados

Modo: lake.
Ciclos no grafo: nenhum.
Fidelidade dos alvos: RH: enunciado da Mathlib; NS: ok: fidelidade ao texto oficial

| Lema | Estado | Detalhe | Circularidade | Alertas |
|---|---|---|---|---|
| RH-L1 | NumericTruth | D_1500 < 1/100 (margem 0.00375588) | núcleo ≡ alvo (certificado): CotaResidual ↔ RiemannHypothesis | R6: o núcleo é o próprio problema; a decomposição não reduziu a dificuldade |
| RH-L2 | LogicalTruth | ATK.Lemas.RH.limite_de_cota | REFORMULAÇÃO: RH-L1 ≡ alvo | — |
| RH-L3 | LogicalTruth | ATK.BaezDuarteBridge.baezDuarteCriterion | incondicional | — |
| RH-L4 | LogicalTruth | ATK.Lemas.RH.montagem | REFORMULAÇÃO: RH-L1 ≡ alvo | — |
| RH-L1x | LogicalTruth | ATK.Lemas.RH.cotaResidual_externa | incondicional | dependência externa: lsernau/grh-lean@72fead10 |
| NS-L1 | LogicalTruth | ATK.NSContinua.energia_decresce | incondicional | — |
| NS-L2 | LogicalTruth | ATK.NSContinua.enstrofia_deriv_abs | incondicional | — |
| NS-L3 | LogicalTruth | ATK.NSEnergia.termo_enstrofia_le | incondicional | — |
| NS-L4 | LogicalTruth | ATK.NSPequeno.enstrofia_limitada | incondicional | alcance restrito: dado pequeno: b·M² < a |
| NS-L5 | LogicalTruth | ATK.NSCriterio.criterio | incondicional | — |
| NS-L6 | Unresolved | supercrítico: y′ ≤ −a·y + b·y³ com ∫y finita não exclui explosão; falta controle além da energia | incondicional | — |
| NS-L7 | LogicalTruth | ATK.Lemas.NS.fechamento | REDUÇÃO (recíproca não provada): ClayStatementA modeloNS → CotaAPriori não formalizada (unicidade + continuidade da enstrofia em [0,T]) | — |
| RH-R1 | LogicalTruth | ATK.Lemas.RH.cotaResidual_of_rh | incondicional | — |
| RH-Q1 | LogicalTruth | ATK.Lemas.RH.ordem_trocada_falsa | incondicional | — |
| NS-Q1 | LogicalTruth | ATK.Lemas.NS.variante_trivial | incondicional | — |

## Quantificadores e domínio

- RH-L1 · quantificadores: ok: ∀ N ∃ c com ε fixo é falsa (N = 0, D_0 = 1): o ∃ N depende de ε
- RH-L1 · dominio: ok: integrando de residualSq integrável em (0,∞): sem valor-lixo de Bochner
- RH-L1 · dominio: ok: domínio não degenerado: D_0 = ‖χ‖² = 1
- NS-L6 · quantificadores: ok: com ∃ B depois de ∀ t a cota é trivial: B depende de (u₀, T), não de t
- NS-L6 · dominio: ok: domínio não vazio: dado nulo admissível
- NS-L6 · dominio: ok: hipótese SmoothOn satisfeita pelo dado nulo
- NS-L6 · dominio: pendente: enstrophy é sSup: o singleton (unicidade) só existe dentro de NSCriterio.criterio (have hens); exportar como lema
