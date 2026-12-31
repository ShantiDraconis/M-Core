# Entrega 31/12 — Beal: canal do primo repetido para p = 2 (soma)

Bloqueios ativos: Hodge-B5 BLOQUEADO_COM_MOTIVO (#515). Registro mestre 340 UNVERIFIED / 2836, terminal_discharge 0. 0/11; 0/7.

## [1] Enunciados (`ATK/BealCanalDois20261231.lean`)
- `dvd_sub_one_of_dvd_add_pow_two_pow`: `l` primo ímpar, `l ∤ B`, `l ∣ A^(2^j) + B^(2^j)` ⇒ `2^(j+1) ∣ l − 1` (ordem de `A/B` em `ZMod l` é `2^(j+1)`).
- `canal_dois_soma`: `a, b` coprimos, `2^(k+1) ∣ x`, `2^(k+1) ∣ y`, `aˣ + bʸ = c^z`, `z > 0` ⇒ todo primo ímpar `l ∣ c` tem `2^(k+2) ∣ l − 1`.
- `tres_nao_divide`: com `2 ∣ x` e `2 ∣ y`, `3 ∤ c`.

O `AllPrimePowerRestriction` do main (#509) cobre só `p` ímpar; esta é a parte `p = 2` na orientação soma. As duas orientações diferença com `p = 2` continuam sem formalização.

## [2] Hash
`60e8ec1ff57fd94f24fefc8eebf0fe2c9ea411cee08e83879b7a6274b52a0d14`

## [3] Axiomas
Os três: [propext, Classical.choice, Quot.sound].

## [4] Compilação
ce.sh OK; leanchecker 0; ATKExtra rc 0; ciclos `0 []`.

## [5] Tabela
| Teorema | Axiomas | Estado | Bloqueio |
|---|---|---|---|
| canal_dois_soma | padrão | RESTRIÇÃO (toda solução) | não exclui família |
| tres_nao_divide | padrão | SUBCLASSE | — |

## [6] Conhecido × novo
O lema de ordem é clássico (primos de `A^(2^j)+B^(2^j)`); novo no kernel.

**Correção do #524:** `sem_F6_pp_q_c_23p` (BealCanalBase23p) é o caso `k = 0` de `no_sum_without_prime_power_channel`, que já estava no main (#509). Não é resultado novo; o que o #524 acrescenta é só nomear a subclasse {2,3,p}.

## [7] Bloqueio mínimo
Beal F4 ∪ F6: excluir o canal em toda solução (p ímpar e p = 2); orientações diferença com p = 2.

## Autoauditoria
1 Não. 2 Não. 3 Não. 4 Não (busca por `orderOf_eq_prime_pow` e afins no ATK: só este arquivo). 5 Não.


## Adendo (M-Core #526): orientações diferença com p = 2
`ATK/BealCanalDoisDif20261231.lean` `62b7014a56c8f2a2071e1cfafb127822dfe48dec4aae7effc84b7dbfb22a31e9`
- `canal_dois_diferenca`: `k ≥ 1`, `2^(k+1) ∣ y`, `2^(k+1) ∣ z`, solução coprima ⇒ existe primo `l ∣ a` com `2^(k+1) ∣ l − 1` (S = C^(2^k) + B^(2^k) divide aˣ, S ≡ 1 ou 2 mod 4, S > 2).
- `canal_dois_diferenca'`: a outra orientação (canal em `b`).
- Auxiliares: `sq_mod_four_of_odd`, `existe_primo_impar`.
- Axiomas: [propext, Classical.choice, Quot.sound]; leanchecker 0; ATKExtra rc 0; ciclos 0.
- Com `canal_dois_soma` (#525), as três orientações têm restrição para p = 2 (a soma como restrição nos primos ímpares de c; as diferenças como canal existente, com expoente 2^(k+1) e k ≥ 1). O caso k = 0 nas diferenças fica aberto (C + B pode ser potência de 2). Não exclui família.

## Adendo (M-Core #527): soma com p = 2, existência do primo
`ATK/BealCanalDoisExiste20261231.lean` `fe5b9ecfc48fff6b2e55476806f75da3dc312ad46eb541c649c8ad803ecec4be`
- `canal_dois_soma_existe`: `2^(k+1) ∣ x`, `2^(k+1) ∣ y`, `x, y > 0`, `z ≥ 2`, solução coprima ⇒ `c` tem primo `l` com `2^(k+2) ∣ l − 1` (`c` é ímpar: com `a, b` ímpares a soma é ≡ 2 mod 4; e `c > 1`).
- Axiomas padrão; leanchecker 0; ATKExtra rc 0; ciclos 0.
- Com #525 e #526, p = 2 tem canal existente nas três orientações (diferenças com k ≥ 1). Restrição, não exclusão.

## Adendo (M-Core #528): consumidor em Q3 (família F3, dois expoentes 4)
`ATK/BealQ3CanalDois20261231.lean` `135eb493afe75beb5be429db959123cc554bf02ddd41fe800bf591217622f287`
- `q3_soma_44q`: `a⁴ + b⁴ = c^q` (q ≥ 2, coprimos) ⇒ todo primo ímpar de c é ≡ 1 mod 8, e existe um.
- `q3_soma_44q_sub`: subclasse excluída — c com primo ímpar ≢ 1 mod 8 (3, 5, 7, 11, 13, …) não tem solução coprima.
- `q3_dif_4q4`: `a^q + b⁴ = c⁴` ⇒ a tem primo ≡ 1 mod 4.
- Axiomas padrão; leanchecker 0; ATKExtra rc 0; ciclos 0. Q3 continua aberta fora dessas subclasses.

## Adendo (M-Core #529): Q3 (4,4,q) sob ponte publicada — CONDICIONAL
`ATK/BealQ3PonteBEN20261231.lean` `8cb0a55cb9e5a72bf1b66c11edd2b042179237ea06d25c582093b79857e0c1e6`
- `PonteBEN` (hipótese): Bennett–Ellenberg–Ng, "The Diophantine equation A⁴ + 2^δ B² = Cⁿ", Teorema 1: `A⁴ + B² = Cⁿ` sem solução em coprimos para `n ≥ 4`. Texto do teorema conferido no PDF da página de M. A. Bennett (personal.math.ubc.ca); periódico não conferido.
- `q3_44q_de_ben`: `PonteBEN → a⁴ + b⁴ ≠ c^q` (q ≥ 4, coprimos positivos). Axiomas [propext, Quot.sound]; leanchecker 0; ciclos 0.
- Estado: CONDICIONAL (equivalente a usar o teorema publicado como hipótese; não é baixa). Ficam fora: q = 3 e as orientações (4,q,4), (q,4,4).
- Busca prévia no ATK por "Ellenberg" / `A ^ 4 + B ^ 2`: nenhuma ocorrência anterior.

## Adendo (M-Core #530): Q3 (4,q,4) e (q,4,4) sob ponte publicada — CONDICIONAL
`ATK/BealQ3PonteDarmon20261231.lean` `1adae456128c34b8d536f15b3d278517813218a5a4765b5e337ab0ae6bd5f314`
- `PonteDarmon44p` (hipótese): H. Darmon, "The equation x⁴ − y⁴ = z^p", Teorema I (sob Shimura–Taniyama): p ≥ 11 primo, gcd(x,y) = 1, sem solução não trivial se p ≡ 1 mod 4, e sem solução com z par. Texto conferido no PDF da página do autor (McGill).
- `q3_4q4_de_darmon`, `q3_q44_de_darmon`: a⁴ + b^q = c⁴ (e a simétrica) sem solução coprima para q ≥ 11 primo com q ≡ 1 mod 4 ou base par. Axiomas padrão; leanchecker 0; ciclos 0.
- Estado: CONDICIONAL. Fora: q ≡ 3 mod 4 com base ímpar; q ∈ {3,5,7}.
- Arquivos com `x⁴ − y⁴` no ATK tratam expoente 2 (`≠ z²`); não é duplicata.
