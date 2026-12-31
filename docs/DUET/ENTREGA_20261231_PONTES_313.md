# Entrega 31/12 — Pontes nos cruzamentos dos pares do #313

Bloqueios ativos: Hodge-B5 BLOQUEADO_COM_MOTIVO (#515, M-private #298). Não reaberto.
Hashes anteriores do dia: #522 Pares313 ba8d04a5….
Prompt usado: pedido do usuário em 31/12 22:30 ("Entao crie os arquivos e cadeias que elas vao se cruzar").
Registro mestre lido do arquivo: 340 UNVERIFIED, terminal_discharge true = 0.

## [1] Enunciados exatos

RH (`ATK/RHCadeiaJanelas20261231.lean`), cruzamento dos 46 pares de composição:
- `Cadeia : List ℝ → Prop` (cada par consecutivo `NaReta`).
- `rhate_de_cadeia`, `cadeia_de_rhate`, `rhate_iff_cadeia`: para lista ordenada com início ≥ 0,
  `RHateSup T ∧ Cadeia (T :: l) ↔ RHateSup (último)`.
- `fronteiras`: as 45 fronteiras (Platt–Trudgian, Arb, `JC` = linha #1 e as 42 janelas `b`…`aq` lidas de
  `ClayRiemannProof/Continuacao.lean`, contíguas); `fronteiras_ordenadas`.
- `rh_ate_aq : (RHateSup 3000175332800 ∧ Cadeia fronteiras) ↔ RHateSup 3000209302471`.
- `N a b := #Janela a b`, `janela_union`, `janela_disjoint`, `N_add`, `contagem_quatro_faixas`
  (linhas #1420–#1426: 513596 + 513596 + 513595 + 513596 = 2054383).

Beal (`ATK/BealQ4Q6Canal20261231.lean`), cruzamento #1481 (Q4) × #1483 (Q6):
- `canal_repetido`: primo ímpar repetido em dois expoentes ⇒ canal `l` primo na base oposta, `p ∣ l − 1`, `l ≠ p`.
- `canal_F4_F6`: toda solução coprima em F4 ∪ F6 tem esse canal.
- `sem_F4_F6_sem_canal`: sem canal possível nas três bases, sem solução em F4 ∪ F6.

## [2] Arquivos e hashes

- `atk-kernel/ATK/RHCadeiaJanelas20261231.lean` — c72a43c8be043bfb968f4e6b41f4d5eacfdc1688c18f7dfb1910cd971ef4fb3e
- `atk-kernel/ATK/BealQ4Q6Canal20261231.lean` — 7f71322b43ca100ca60f102f527d2e177a5d792c49ea402aa1165e13bb40896a

## [3] Axiomas

Todos os 10 `#print axioms`: `[propext, Classical.choice, Quot.sound]`.

## [4] Log (pino Lean 4.35.0 / Mathlib 56a00585)

    RHCadeiaJanelas: tentativa 1 FALHA (janela_union sem o ponto intermediário explícito); tentativa 2 OK
    BealQ4Q6Canal: OK na primeira tentativa
    leanchecker: rc 0 nos dois
    ATKExtra.lean (com os 2 imports)   sem erro
    varredura de ciclos atk-kernel     0 []

## [5] Tabela

| cruzamento | pares do #313 | ponte | estado | bloqueio |
| --- | --- | --- | --- | --- |
| janelas de RH adjacentes | 46 (composição) | `rh_ate_aq`, `rhate_iff_cadeia` | EQUIVALÊNCIA provada: as 44 janelas + PT ⇔ RH até 3 000 209 302 471 | as janelas são certificados Arb fora do kernel; transporte das definições do clay-riemann-proof não estabelecido |
| contagens adjacentes | 3 (composição) | `contagem_quatro_faixas` | DEMONSTRADO (dadas as 4 contagens e finitude) | contagens são certificados numéricos |
| linha #1 ⇒ #1498 | fora dos pares | `jc_implica_meia` (#522) | DEMONSTRADO | a #1 não tem certificado |
| Beal Q4 × Q6 | 1 (só material) | `canal_F4_F6`, `sem_F4_F6_sem_canal` | RESTRIÇÃO comum provada; não fecha nenhuma família | um argumento que exclua o canal em toda solução |
| BSD baixo × alto (#1024 × #1137) | 1 | — | não construída | o predicado `Realizable` é do atk-bsd-public e não está no kernel |
| BSD mvei (#716, #786, #790, #1508) | 6 | — | não construída | modelo de origem com placeholders, axioma e sorry |
| P vs NP (#900, #901, #2379) | 3 | — | não construída | definições diferentes; a fonte afirma P ≠ NP por axioma |
| Hodge (#1152 × #2217) | 1 | — | não construída | a #2217 contém sorry |

## [6] Conhecido vs. novo; propagação

Conhecido: `naReta_trans`, `rhate_estende`, `naReta_of_rhate`, `rhate_mono`, `D_add`, `cadeia` até `Ji` (#513);
`all_prime_power_restriction_of_solution` (main, `ATK.BealPrimePowerChannel`, primo ímpar); F4, F6 (#520).

Novo: a cadeia por listas nos dois sentidos e a instância até `aq` (#513 ia até `Ji`, 3 000 184 822 471); a
contagem aditiva; o cruzamento Q4 × Q6 pelo canal.

Sobre a restrição de Beal "para potência de qualquer primo" da outra frente: para primo ímpar ela já está no
main desde o #509 (`AllPrimePowerRestriction`). Não reconstruí o caso `p = 2`; é o que os três módulos
ausentes acrescentariam.

Propagação: nenhum produtor foi fortalecido de modo a mudar consumidor do registro; `rh_ate_aq` dá aos
consumidores `rhAteZ_continuacaoN` do clay-riemann-proof uma forma única de suas hipóteses, mas não as dispensa.
Nenhuma linha pendente muda.

## [7] Bloqueio mínimo

RH: certificados das janelas dentro do kernel (ou transporte das definições do clay-riemann-proof); sem isso as
janelas continuam hipóteses. Beal: excluir o canal do primo repetido em toda solução coprima de F4 ∪ F6.

## Autoauditoria

1. Axioma fora do padrão? Não.
2. Conclusão como premissa? Não: `rh_ate_aq` é equivalência marcada como tal; a restrição de Beal parte da
   solução e chega ao canal, sem usar Beal.
3. Lema sem prova nem import? Não.
4. Duplicata do main / banco v2/v3? Não: estende `cadeia` do #513 de `Ji` para `aq` e generaliza para listas.
5. Compila sem ciclo? Sim.

Registro mestre: 340 pendências (lido do arquivo), 0/11, 0/7, 0 baixas.
