# Certificado dos lemas dos produtores (RH e NS)

Emitido em 2026-12-08T21:42:52+00:00 por compilação real; nada neste arquivo foi digitado à mão.

- Lean: `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`
- Toolchain: `leanprover/lean4:v4.34.1` · Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`
- Base M-Core: `43000a9c32f26d8c22da1accce20c53384cecb67` (origin/main) · arquivos de lemas de `lemas/produtores-rh-ns@3f7d77b482`
- Compilação: 3777 tarefas, 0 erros; clones rasos por git no commit exato do lake-manifest; Mathlib compilada do código-fonte (cache da Mathlib inacessível pelo proxy).
- Máquina: 2 CPUs, Linux-6.18.44-fc-v1362-x86_64-with-glibc2.39
- Axiomas permitidos: propext, Classical.choice, Quot.sound
- Fechamento automático (bateria aesop, simp_all, positivity, nlinarith, norm_num, decide, exact?): RH-L1 e NS-L6 não fecharam.

Modo: lake + fechamento.
Ciclos no grafo: nenhum.
Fidelidade dos alvos: RH: enunciado da Mathlib; NS: ok: fidelidade ao texto oficial

| Lema | Estado | Detalhe | Circularidade | Alertas |
|---|---|---|---|---|
| RH-L1 | NumericTruth | D_1500 < 1/100 (margem 0.00375588) | núcleo ≡ alvo (certificado): CotaResidual ↔ RiemannHypothesis | R6: o núcleo é o próprio problema; a decomposição não reduziu a dificuldade |
| RH-L2 | LogicalTruth | ATK.Lemas.RH.limite_de_cota | REFORMULAÇÃO: RH-L1 ≡ alvo | — |
| RH-L3 | LogicalTruth | ATK.BaezDuarteBridge.baezDuarteCriterion | incondicional | — |
| RH-L4 | LogicalTruth | ATK.Lemas.RH.montagem | REFORMULAÇÃO: RH-L1 ≡ alvo | — |
| RH-L1x | Unresolved | arquivo não compila | incondicional | dependência externa: lsernau/grh-lean@72fead10 |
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

## SHA-256 dos arquivos certificados

- `ATK/BaezDuarteBridge.lean`: `6cb5d5346a77a4bb236de5c8dd10bfa1753492dc43016a87424d69c148f355a7`
- `ATK/Lemas/NS/CotaGrande.lean`: `8e80bded2ff10557d3695b1c87007a8c397ccee08bec21acd2d8693f8ef5e265`
- `ATK/Lemas/NS/DadoPequeno.lean`: `424a949869ce52cf9d995261906b8e16f2fa65a56881ca48f5fcc846bb9c0088`
- `ATK/Lemas/NS/Energia.lean`: `4189e0417a8d4076dd20ce699b70ad62ca32390778d6d8c362f6a06ea9f63a2e`
- `ATK/Lemas/NS/EvolucaoEnstrofia.lean`: `8ec41b03aa32c9f9ffcdcb44331752797db9d812ff3ba7aaeebffed891be3cbf`
- `ATK/Lemas/NS/Fechamento.lean`: `db75191a1d56a278f28c52297a370f64a986880206ab532057bfea74ea407427`
- `ATK/Lemas/NS/Identificacao.lean`: `3ce70bcf58a89773abd639d3a30ba85a6e63cd3e4e40ea01274461b3c63eb2c1`
- `ATK/Lemas/NS/Interpolacao.lean`: `95fde5943efddfb939161fc951cad5e733abd09190dcc0be6596f08965da8898`
- `ATK/Lemas/NS/Quantificadores.lean`: `7a32d0badd9ac6865f967630519b0021e1beab91777b8300678c0856ec2226bf`
- `ATK/Lemas/RH/CotaResidual.lean`: `f4375efa514e67438e5d3bd2bf248686e2a06a680ff263ea68295a48d4d3ab9e`
- `ATK/Lemas/RH/CotaResidualExterna.lean`: `505453687d79a512bcc8f1d6de38adfc68e83e00a8d020556d7af8cfc05dfa45`
- `ATK/Lemas/RH/Limite.lean`: `3f382ae14a927401b47f11f680ebcfe9160f0befa1a6a8b0a9cce491e6b213b7`
- `ATK/Lemas/RH/Montagem.lean`: `b2a19e0db05109eb3e95cd815ef50e6efb121fba839d2c8ee23ad6e4cc6a1633`
- `ATK/Lemas/RH/Quantificadores.lean`: `125d3c73678437116e12191a8a9fce2ac7b8e3f23fd39772c47fce538200a13f`
- `ATK/Lemas/RH/Reciproca.lean`: `7cb4d523a791c72e62b9f5898427a1b2e93ba17a47ff158a1fda82b42fffb7c5`
- `ATK/Lemas/RH/Transferencia.lean`: `4e62d3e668d0e7a86fb2639ba64d3f7a2e9fac5e6487fb1f6717c3c4a916c221`
- `ATK/LigacaoNS.lean`: `3f3783fc28394feb2d42b2bc6a0b8960ccf9b72217ed4e23560578be20bddf76`
- `ATK/RiemannFaithful.lean`: `269bfe14fa25f1d369c074c2bcb3416e1fd4b1df63a0c23d0773e3d691322c11`

Escopo: este certificado vale para o toolchain e a Mathlib acima. `RH-L1x` (prova externa) exige o toolchain v4.35.0 do PR #203 e não faz parte dele. O portão `universal_green.py` e as flags não foram alterados.
