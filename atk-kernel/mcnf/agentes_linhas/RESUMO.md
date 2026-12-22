# Sete agentes, um por linha (08/12/2026)

Leitura de codigo e literatura. Nada foi compilado. Nenhum passo fecha L, B ou O. Resultado: 0/7.

## Achado sobre o auditor (conferido no codigo, nao testado no kernel)
`universal_green.py` e `instalar_portao.py` nao conferem qual definicao entra em `modeloGenuino`.
NS, PNP, Hodge, BSD e YM podem ser acesas com um modelo vazio (ver `ATK/F1YM.lean: modeloVacuo`).
Hodge/BSD/YM dependem do status digitado da ligacao; NS/PNP ja estao CLOSED. RH e Beal nao sao afetadas.

## Proximo passo terminavel por linha
| Linha | Passo | Toca a obrigacao aberta? |
|---|---|---|
| RH | B10 em tres lemas (deducao no papel, sem revisao) | nao (B10 nem e ponte do portao RH) |
| Beal | Darmon-Merel na posicao de base, sob hipotese nova DMDif | reduz a cobertura residual, condicionalmente |
| NS | Clay(A) para dados pequenos (Leray) | nao |
| P vs NP | cota de Schnorr 3(n-1) | nao |
| Hodge | teoremas das instancias degeneradas; universo {1,0} x {0,0} no portao | nao |
| BSD | cota |a_n| <= n^2 e convergencia em Re s > 3 | nao |
| YM | su(2) como testemunha de CompactaSimples | nao |

Relatorios completos: RH, Beal, NS, PNP, Hodge, BSD, YM (.md) e Beal_passo2.lean.
Afirmacoes dos relatorios nao listadas como conferidas sao leitura dos agentes.
