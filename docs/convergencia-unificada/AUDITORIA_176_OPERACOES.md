# Auditoria curta do catálogo de 176 operações (21/12/2026)

O catálogo é de **instrumentos**, não de obrigações. Esta auditoria diz, por bloco, o que já
existe no `atk-kernel` (com um arquivo de exemplo), o que é redundante com o que já existe e o
que reduz uma lacuna real agora. Contagem de arquivos por busca textual em `atk-kernel/ATK`
(indicativa, não é prova de uso).

| Bloco | IDs | Já existe (exemplo) | Redundante / sem efeito agora | Reduz lacuna real agora |
| --- | --- | --- | --- | --- |
| 1. Unificação lógica e semântica | 01–16 | 01 nesta PR (`ConvergenceLedger`, `Coexistence`); 02–05 em `ClosureLinks`, `UnifiedPolarity`, `ConflictResolution`; 13 em `MundoHipotetico`; 14–15 nesta PR (`no_explosion`, `terminal_nontrivial`); 16 = estados `CONVERGING` vs `CLOSED_MATH` | 09–12 (normalização e equivalências genéricas) não mudam nenhuma lacuna sozinhas | 01 + 06/07: o conflito RH × O1 produziu `O1_exclui_margem` |
| 2. Decomposição e isolamento | 17–34 | 17–20 no registro de obrigações (B/O/L); 23 em `ResidualResolution`, `ResiduosExatos`; 29–30 em `ObrigacoesMinimas` | 24–27 (interseção/união/diferença de estruturas) sem conteúdo matemático novo | 23 + 29: resíduo de RH reduzido a `D_∞ = 0` vs `D_∞ > 0` (`rh_unificada`, `nao_rh_unificada`) |
| 3. Confronto dos sete problemas | contagens | `Intersections/*`, `CROSS_SURGERY_MC09.json` | contar 21/42/91/127/128/2186 configurações não é progresso | só pares com lema compartilhado real (hoje: RH × O1) |
| 4. Álgebra | 35–50 | 44–47 em `XiTP` (menores de Toeplitz, condensação, positividade total), `ToeplitzTN`; 48 em `EspectralDN` | 35–43 como operações soltas | 46: condensação `cD₃` testada nos coeficientes de Ξ (`numerics/xi_condensation.py`) |
| 5. Análise | 51–72 | 51–53 (`HasDerivAt`, 80 arquivos), 55–58 (integrais), 59–60 (Fourier, Mellin), 65–66 (`Tendsto`, uniforme), 69–72 (`AnalyticAt`, continuação) | 61 (Laplace, 1 arquivo) sem uso nas lacunas | 65: `D_N → D_∞` provado é a espinha da rota RH |
| 6. Cotas e desigualdades | 73–90 | 73–76 (`DN_nonneg`, `iInf`), 82 (energia NS), 87 (`ASWReciproca`), 89 (`DN_antitone`) | 84–86 (Sobolev, interpolação, coercividade: 1–2 arquivos) sem ligação a O3 ainda | 73/79: margem uniforme `D_N ≥ ε` = ramo de refutação de RH |
| 7. Geometria, topologia, aritmética | 91–110 | 101 (curvas elípticas, 37), 102–103 (zeta, L), 105–110 (Beal, Fermat, descida) | 91–100 (cohomologia, fibrados, moduli): faltam L3/L5 na Mathlib | 105: rota Π¹ de Beal (refutação = contraexemplo finito) |
| 8. Computação e física | 111–128 | 111–113 (`ModeloPNP`, Cook–Levin), 117–120 (NS, explosão), 125–128 (`YMReconstrucao`, `OS*`) | 123–124 (teoria gauge, medida quântica): sem objeto na Mathlib | 120: três regimes da comparação NS com ponto exato `b y₀² = a` |
| 9. Indeterminados e zeros | 129–146 | 129–136 (`ForaDaLinha`, `ArgPrincipio`), 137 (`Indeterminacy`), 140 (fronteira, nesta PR) | 144–146 (regeneração, ruptura, compensação): **sem definição matemática**, não usados | 140: `Frontier` e `fronteira_de_residuo_vazio` |
| 10. Habitantes e testemunhas | 147–162 | 147–152 nesta PR (registros, `PiOneRoute.ind_tendsto`), 155 (rota Π¹), 162 (`TerminalCertificate`) | 157–158 (modelos/contramodelos genéricos) | 152: testemunha de convergência `DN_tendsto_iInf` |
| 11. Leis de convergência | 10 leis | Exclusividade (`exclusividade`), Dualidade (`UnifiedRoute`), Residualidade (`residuo`), Fechamento (`TerminalCertificate`) | — | Exclusividade impede transportar (1,1) para o clássico |
| 12. Quatro estados | (0,0)…(1,1) | `V4`, `eval`, `Entails` nesta PR | — | registra `FINAL_ROOT habitado = (0,0)` |
| 13. Certificação final | 163–176 | 168–169 (`check_gate.py`), 171–176 (gate Railway, `VERIFIED_INDEX`) | — | modo `unified` no gate |

As **205 regras de integridade** citadas não foram encontradas como arquivo neste repositório
(busca por "205" em `registro/`, `docs/`, `universal/` e `atk-kernel/`). As regras que regem
este trabalho estão em `registro/CONVERGENCE_POLICY.json` e na memória do projeto. Se elas
existem em outro repositório, falta indicar onde.

## Os 15 mecanismos transversais

Positividade, dualidade, espectralidade, convergência, residualidade, obstrução, invariância,
compacidade, coercividade, rigidez, reconstrução, decomposição, fatoração, equivalência e
fechamento entram como rótulos dos blocos acima, **sem estrutura nova**. Os que têm objeto no
kernel nesta PR: positividade e espectralidade (`detA3_vandermonde`, `R_eq_zero_iff`),
dualidade (`UnifiedRoute`, `UnifiedTheorem`), convergência (`DN_tendsto_iInf`, `E_tendsto`,
`PiOneRoute.ind_tendsto`), residualidade (`reducao_residual`, `residuo`), obstrução
(`testemunha_finita`, `O2_lado_refutacao`), equivalência (`rh_unificada`, `O2_iff_caixas`) e
fechamento (`TerminalCertificate`).

## Obrigações novas registradas (PROOF_REQUIRED), sem axiomatizar

* Herglotz: para `cⱼ ∈ ℂ` somável e fechada por conjugação, `Σ 1/(cⱼ − t)` é Herglotz ⟺
  `∀ j, cⱼ ∈ ℝ`; depois `RH ⟺ 𝒮 = −∂ₜ log Ξ(√t)` Herglotz (fatoração de Hadamard de Ξ).
* Momentos: `(∀N, A_N ⪰ 0 ∧ B_N ⪰ 0) ⟺ ∀ j, w_j > 0` para `S_n = Σ m_j w_j^n` somável.
* Testemunha por interpolação para uma família somável com um `w_j` não real.
* Ligação de `ATK.ZeroDeviation.M` com os zeros não triviais de `riemannZeta`.
* `PARAMETER_UNRESOLVED` (objetos que faltam na Mathlib): Hodge (cohomologia racional e mapa de
  classe de ciclo de variedades projetivas complexas), Yang–Mills (teoria quântica 4D e espectro
  do hamiltoniano), BSD (função L de `E/ℚ` e posto analítico no modelo completo), NS (desigualdade
  diferencial da enstrofia no modelo genuíno).
