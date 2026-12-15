# Decomposição dos produtores em lemas — estado real (2026-12-08)

Fonte: leitura de `ATK/RiemannConcrete.lean`, `ATK/NecessidadeRH.lean`,
`ATK/Conditional/NavierStokes.lean`, `scripts/obligations.json`. Nada compilado nesta sessão.
Campos por lema: proposição · parâmetros · alcance · evidência · estado · causa.

## RH (produtor: `Tendsto DN atTop (𝓝 0)`)
| Lema | Proposição | Evidência | Estado |
|---|---|---|---|
| R1 transferência | `DN N ≤ residualSq N c` ∀ c | `RiemannConcrete.DN_le_residualSq` | PROVADO |
| R2 monotonia/convergência | `D_{N+1} ≤ D_N`; `D_N → inf` | `DN_antitone`, `DN_tendsto_iInf` | PROVADO |
| R3 Báez-Duarte | `RH ⇔ D_N → 0` | `NecessidadeRH.rh_iff_DN` (sem pontes) | PROVADO |
| R4 núcleo | ∀ε>0 ∃N ∃c, `residualSq N c < ε` | `mcnf/DecomposicaoRH.lean`: `rh_iff_nucleo` (equivale a RH) | **ABERTO** |
Conclusão: toda a cadeia em torno do produtor já está no kernel; resta R4, e R4 ⇔ RH, então não há
lema menor conhecido. Correção de afirmação anterior (desta sessão): o `D_N` concreto E o critério
de Báez-Duarte JÁ estão provados no M-Core (`ATK/RiemannConcrete`, `ATK/NecessidadeRH`). O que eu
chamei de `htransfer` já existe como R1. Só a cota `log(N+2)·Q_N ≤ C` (via multiplicadores λ) é
nova e continua sem prova; sua ligação com `residualSq` NÃO está estabelecida.

## NS (produtor: `EnstrophyAPrioriBound M.ns`)
Enunciado real: ∀u₀ admissível, ∀T>0, `SmoothOn u₀ T` ⇒ ∃B, ∀t∈[0,T), `enstrophy u₀ t ≤ B`.
Com a ponte `EnstrophyBlowupCriterion` (Leray; PROVADA, B3), `ns_conditional` dá `ClayStatementA`.
O "B" depende de u₀ e T: não é cota quantitativa, é regularidade até T (equivale a não-explosão).
| Lema | Estado | Observação |
|---|---|---|
| energia (Leray) | conhecido, base em `BaseLerayL2` | não limita a enstrofia |
| evolução da enstrofia / Riccati / cota cúbica | LOCAL só | o próprio arquivo: dá regularidade local |
| rota G5 `S ≤ θνz + C·y²` | REFUTADA (12/10/2026, escala) | `ns_19_false` |
| fechamento global (termo de estiramento) | **ABERTO** | é o problema |
`producer_equivalence = null`: "fechamento com `clayA_iff`" não é lema; `clayA_iff` é a ligação L1.

## P vs NP
B4 provada (SAT ∈ NP, Cook–Levin). Resta O4 `SAT ∉ P` (único lema; sem decomposição menor
conhecida; só Shannon não construtivo e cota linear explícita).

## Hodge, BSD, YM, Beal
Ver `MAPA_EVIDENCIAS_2026-12-08.md`: faltam ligações (L3, L4, L5) antes do produtor.

## Sobre a regra "formalizar o conhecido primeiro"
Conflita com a regra do titular (nov/2026): "proibido formalizar no ATK o que já é conhecido".
Decidir qual vale antes de abrir trabalho de formalização de lemas clássicos.
