# Entrega 31/12 — Beal Q5–Q7: prova, refutação e bloqueio mínimo

Bloqueios ativos: Hodge-B5 BLOQUEADO_COM_MOTIVO (#515, M-private #298). Não reaberto.
Hashes anteriores do dia: #517 BurnolReciproca 33a6af27…; #520 BealProdutores931 33119979….
Prompt usado: escolha do usuário em 31/12 20:51 ("Atacar Q5–Q7").

Famílias (de `ATK.BealProdutores931`, expoentes reduzidos 4 ou primo ímpar): Q5 = um 4 e dois primos
distintos; Q6 = nenhum 4, dois primos iguais e um distinto; Q7 = três primos distintos.

## [1] Enunciados exatos

- `SomaZero p q r := ∀ x y z : ℤ, x,y,z ≠ 0 → dois a dois coprimos → x^p + y^q + z^r ≠ 0`.
- `sem_of_odd_r : Odd r → SomaZero p q r → Sem p q r`; `sem_of_odd_pq : Odd p → Odd q → SomaZero p q r → Sem p q r`;
  `somaZero_swap12`, `somaZero_swap23`; `seis_orient` (três ímpares, 6 orientações); `tres_orient` ((p,p,q), 3 orientações).
- Q5: `q5_345 : PonteSS345 → Sem` nas 6 orientações de {3,4,5}.
- Q6: `q6_33q : Ponte33q → q primo, 5 ≤ q ≤ 10⁹ → Sem 3 3 q ∧ Sem 3 q 3 ∧ Sem q 3 3`;
  `q6_ds : PonteDS → {5,5,7}, {5,5,19}, {7,7,5}` em todas as orientações;
  `q6_pp3 : PonteDMCuboZ → p primo ≥ 5 → (p,p,3)` em todas as orientações.
- Q7: `q7_357 : Ponte357 → Sem` nas 6 orientações de {3,5,7} — ponte NÃO_VERIFICADA.
- `familias_corretas`: (3,4,5), (4,5,3) ∈ F5; (3,3,5), (5,7,5), (7,7,5), (5,5,3) ∈ F6; (3,5,7) ∈ F7.

Pontes (hipóteses, nunca axiomas), conferidas hoje nas fontes:
- `PonteSS345`: Siksek–Stoll, Bull. LMS 2012, `x³ + y⁴ + z⁵ = 0`.
- `Ponte33q`: `(3,3,n)`, `3 ≤ n ≤ 10⁹` (Kraus 1998; Chen–Siksek 2009; Freitas; survey arXiv:2412.11933,
  tabela 1.1). Usada só para primos `5 ≤ q ≤ 10⁹`.
- `PonteDS`: Dahmen–Siksek, Acta Arith. 164 (2014), teoremas 1 e 2 (incondicionais; os casos 11 e 13 dependem
  de GRH e ficaram de fora).
- `PonteDMCuboZ`: Darmon–Merel 1997, `(n,n,3)`, forma inteira (mais forte que a `DarmonMerelCube` natural
  do kernel; dá as orientações (p,3,p) e (3,p,p)).
- `Ponte357`: arXiv:2609.26996 (P. Chocian, 22/09/2026), preprint sem revisão por pares, com computação
  Magma/PARI/Sage. NÃO_VERIFICADO.

## [2] Arquivos e hashes

- `atk-kernel/ATK/BealQ567_20261231.lean` — SHA-256 11274a674ae3ebc9bb9f3bc30196015843bc57c8a5eca401d5a19614c064b065.
- `docs/DUET/q567/busca.py` — a17ae63cb36545b87cfc3288170d0042d47002c4f14056e9437ad3f90a6479d8.
- `docs/DUET/q567/saida_1e12.txt` — 5a5e7d5c3bf64eae49d0804f4ee94d226b616de0038b14fab5b32d176a6f56b6.
- `docs/DUET/q567/saida_1e13.txt` — 3a7470e83dd077216e37a8ec12ec6add0e8310c668deee3aebb34b0433b518cd.

## [3] Axiomas

Os 12 `#print axioms` dão subconjuntos de `[propext, Classical.choice, Quot.sound]`.

## [4] Log (pino Lean 4.35.0 / Mathlib 56a00585)

    tentativa 1: FALHA (decide sem instância em familias_corretas)
    tentativa 2: OK ATK/BealQ567_20261231 (norm_num [F5, F6, F7])
    leanchecker ATK.BealQ567_20261231   rc 0
    ATKExtra.lean (com o import novo)    sem erro
    varredura de ciclos atk-kernel       0 []
    sem sorry / native_decide / implemented_by / unsafe / axiom

Busca numérica (refutação, fora do kernel): `python3 -I busca.py L`, expoentes 3..61 reduzidos.

    L=10^12: 11.307 potências, 56.883.881 pares, soluções coprimas em Q5–Q7: 0
    L=10^13: 23.798 potências, 251.611.237 pares, soluções coprimas em Q5–Q7: 0
    sanidade sem filtro de coprimalidade (L=10^6): 33 soluções não coprimas achadas, ex. 2³+2³=2⁴, 3³+6³=3⁵

## [5] Tabela

| família | subfamília | teorema | ponte | estado | bloqueio mínimo |
| --- | --- | --- | --- | --- | --- |
| Q5 | {3,4,5}, 6 orientações | `q5_345` | Siksek–Stoll 2012 | CONDICIONAL (ponte publicada) | formalizar a ponte (descida parcial em curvas hiperelípticas) |
| Q5 | resto (4,p,q) | — | nenhuma na literatura conferida | ABERTO | tudo |
| Q6 | (3,3,q), q primo ≤ 10⁹, 3 orientações | `q6_33q` | Kraus; Chen–Siksek; Freitas | CONDICIONAL | ponte + q > 10⁹ |
| Q6 | {5,5,7}, {5,5,19}, {7,7,5} | `q6_ds` | Dahmen–Siksek 2014 | CONDICIONAL | ponte |
| Q6 | (p,p,3), p ≥ 5, 3 orientações | `q6_pp3` | Darmon–Merel 1997 (forma ℤ) | CONDICIONAL | ponte (modularidade) |
| Q6 | resto | — | — | ABERTO | demais (p,p,q) |
| Q7 | {3,5,7}, 6 orientações | `q7_357` | preprint 2609.26996 | NÃO_VERIFICADO | revisão da ponte + formalização |
| Q7 | resto | — | — | ABERTO | núcleo genérico de Beal |
| Q5–Q7 | soluções coprimas com potências ≤ 10¹³ | busca.py | — | NENHUMA (evidência numérica, não kernel) | — |

## [6] Conhecido vs. novo

Conhecido: `Sem`, `F5`–`F7`, `beal_iff_sete` (#520); `DarmonMerelCube` natural (BealDarmonMerel).
Os teoremas das pontes são literatura publicada (e um preprint), não formalizados.

Novo: a forma `SomaZero` e os lemas que a levam a todas as orientações naturais; as subfamílias de Q5,
Q6 e Q7 sob pontes conferidas, cada uma separada por estado; a busca numérica com script e saídas versionados.

## [7] Bloqueio mínimo

Nenhuma subfamília de Q5–Q7 fecha sem ponte: todas as que a literatura resolve usam modularidade, Chabauty
ou descida em curvas de gênero ≥ 2, ausentes da Mathlib no pino. Rotas tentadas:
1. prova por pontes publicadas — feita, condicional;
2. refutação numérica — 0 contraexemplos até 10¹³.
Uma rota incondicional elementar (congruências) não foi tentada no kernel: a literatura não conhece
obstrução local que feche uma família inteira dessas.
Q7 (três primos ímpares distintos) continua sendo o núcleo genérico; a única subfamília com prova anunciada
é {3,5,7}, de um preprint sem revisão.

## Autoauditoria

1. Axioma fora do padrão? Não.
2. Conclusão como premissa? Não: as pontes são casos de assinaturas fixas publicados, não Beal; cada uso
   está marcado CONDICIONAL; a do preprint, NÃO_VERIFICADO.
3. Lema sem prova nem import? Não.
4. Duplicata do main / banco v2/v3? Não; `q6_pp3` estende à forma ℤ e às outras orientações a
   `DarmonMerelCube` natural.
5. Compila sem ciclo? Sim.

Registro mestre: 398 intactas, 0/11, 0/7, 0 baixas.
