# P vs NP — próximos passos que podem ser terminados (08/12/2026)

Resposta direta: **nenhum dos três reduz O4** (`Conditional/PvsNP.lean:42`). São terminais por si, não condicionais para O4.
Todo código abaixo é molde **NÃO COMPILADO**; `:= ?` marca prova a escrever.

## Já está no repositório (não refazer)
- Shannon e família fora de P/poly: `ATK/Shannon.lean:114`, `:147`.
- Cota linear explícita `n ≤ 2s+1`: `ATK/CircuitoExplicito.lean:101` (não está ligada a `FronteiraLinear`).
- `fatia`, `FronteiraLinear`: `ATK/AtaquePvsNP.lean:30`, `:66`.
- P ⊆ P/poly e NP⊄P/poly ⇒ P≠NP: `ATK/PemPpoly.lean:752`, `:771`; P ⊆ NP: `ATK/ModeloPNP.lean:236`.
- Hierarquia de tempo e barreiras: ausentes (`BASES.md:73-74` e `ATAQUE.md:81`, marcados ⬜).

## Correção necessária antes de atacar F4.5
`ATAQUE.md:72,82` e `AtaquePvsNP.lean:15-16` dizem que o recorde é ≈3,1n e põem como alvo `α > 3,1`.
O 3,1n é da base B2 (todas as binárias). A base do repositório é {∧,∨,¬} (`Shannon.lean:32-50`), contida em U2.
Em U2 a cota publicada é **5n − o(n)** (Lachish–Raz 4,5n; Iwama–Morizumi 2002, 5n), e transfere:
um circuito do repositório com s portas dá um circuito U2 com ≤ s portas ∧/∨.
Logo `α ∈ (3,1; 5)` neste modelo é formalização de literatura, não pesquisa nova. A fronteira aqui é `α ≥ 5`.

## Passo 1 (recomendado): Schnorr para paridade e primeira instância de `FronteiraLinear`
```lean
def Par : Linguagem := {w | w.count true % 2 = 1}
def paridade (n : ℕ) (x : Fin n → Bool) : Bool := decide ((List.ofFn x).count true % 2 = 1)

theorem schnorr {n s : ℕ} (hn : 1 ≤ n) (b : Bool) (C : Circuito n s)
    (hC : C.computa = fun x => xor (paridade n x) b) : 3 * (n - 1) ≤ s := ?
theorem par_em_P : Par ∈ classeP := ?
theorem fronteira_paridade (α : ℚ) (hα : α < 3) : FronteiraLinear α := ?
```
- Fonte: Schnorr 1974 (3(n−1) portas ∧/∨ para paridade em U2), eliminação de portas.
  Exposição: https://people.csail.mit.edu/rrw/cs294-2018/gate-elimination.pdf (Teor. 1.2).
- Dependências: `Shannon.Circuito`; `computa_update` (`CircuitoExplicito.lean:72`); `Compilador.computavel`
  (`Compilador.lean:801`, laço `forBits`) para `par_em_P`; `P_sub_NP`.
- Técnica: usar uma representação intermediária (só ∧/∨, fios com sinal, constantes) e traduzir `Circuito` para ela
  sem aumentar a contagem. No modelo, referência a fio inexistente lê `false`, então há constantes grátis a tratar.
- Estimativa (não medida): 300–500 linhas para `schnorr`, menos de 100 para o resto.
- Existe externamente: Complexitylib declara essa cota (https://reservoir.lean-lang.org/@SamuelSchlesinger/complexitylib).
  Toolchain v4.35.0-rc3 contra v4.34.1 daqui, e outro modelo. Não li o código.
- Extensão possível: 4(n−1) contando ¬ (Red'kin 1973; citado de memória, **não verifiquei**), daria `α < 4`.
- Reduz em O4: **nada**. Par ∈ P, logo nunca separa P de NP. A técnica é linear, e O4 por circuitos pede n^k para todo k.

## Passo 2: núcleo diagonal da relativização (metade P^B ≠ NP^B)
```lean
inductive Arvore | sai (b : Bool) | pergunta (q : Palavra) (k : Bool → Arvore)
def exec (B : Set Palavra) [DecidablePred (· ∈ B)] : Arvore → Bool
  | .sai b => b
  | .pergunta q k => exec B (k (decide (q ∈ B)))
def LimProf : ℕ → Arvore → Prop
  | _, .sai _ => True
  | 0, .pergunta _ _ => False
  | d+1, .pergunta _ k => ∀ b, LimProf d (k b)

open Classical in
theorem diagonal (M : ℕ → ℕ → Arvore) (hM : ∀ i, ∃ k, ∀ n, LimProf (n ^ k + k) (M i n)) :
    ∃ B : Set Palavra, ∀ i, ¬ ∀ n, (exec B (M i n) = true ↔ ∃ x ∈ B, x.length = n) := ?
```
- Fonte: Baker–Gill–Solovay 1975 (construção do oráculo B).
- Dependências: só Mathlib. Estágio i: escolher n_i com 2^n > n^k+k e maior que todos os comprimentos já consultados;
  se a árvore rejeita, pôr em B uma palavra de comprimento n_i não consultada. Estimativa: 150–250 linhas.
- **O que NÃO é**: não é o teorema BGS. Falta definir máquina `FinTM2` com oráculo, provar que há só enumeravelmente
  muitas (a menos de renomeação) que se reduzem a `M`, e que a linguagem unária está em NP^B.
  A outra metade (A com P^A = NP^A) exige TQBF/PSPACE, que não existe aqui; não proponho como passo curto.
- Reduz em O4: **nada**. É barreira sobre métodos, e nem a barreira completa.

## Passo 3: núcleo finito das provas naturais
```lean
theorem rr_nucleo {n s : ℕ} {S : Type*} [Fintype S] [Nonempty S]
    (G : S → ((Fin n → Bool) → Bool)) (hG : ∀ z, TemCircuito (G z) s)
    (Q : Finset ((Fin n → Bool) → Bool)) (util : ∀ f ∈ Q, ¬ TemCircuito f s) :
    (Finset.univ.filter fun z => G z ∈ Q).card = 0 ∧
    (Q.card : ℚ) / 2 ^ (2 ^ n) =
      |(Q.card : ℚ) / 2 ^ (2 ^ n) -
        ((Finset.univ.filter fun z => G z ∈ Q).card : ℚ) / Fintype.card S| := ?
```
- Leitura: se Q é grande (densidade δ) e útil contra tamanho s, então Q distingue G de função aleatória com vantagem ≥ δ.
  Construtividade = Q ter circuito pequeno sobre a tabela-verdade (`TemCircuito` em `Fin (2^n)`), o que limita o distinguidor.
- Fonte: Razborov–Rudich 1997. Dependências: `Shannon.TemCircuito`. Estimativa: menos de 80 linhas.
- Franqueza: matematicamente é quase tautológico. O conteúdo de RR está em obter G pseudoaleatório (GGM a partir de PRG)
  e a hipótese de existência desse G **não está provada** (implicaria P ≠ NP). Não registrar como "barreira demonstrada
  incondicionalmente": o lema é incondicional, a barreira é condicional.
- Reduz em O4: **nada**.

## Não recomendado agora
- Hierarquia de tempo (P ≠ EXP, `BASES.md:135`): verdadeira e terminável, mas exige simulador universal para `FinTM2`
  (alfabetos, pilhas e rótulos arbitrários) ou equivalência com o modelo multifita. O custo é alto e não o estimei.
  Complexitylib a declara em multifita. Não reduz O4 (diagonalização relativiza).
- PARITY ∉ AC⁰: já formalizada fora (https://arxiv.org/pdf/2609.24188; também declarada por Complexitylib).

## Nota sobre o registro de O4
`obligations.json` (O4, `progress`) diz que a lacuna é exibir uma família em NP fora de P/poly. Isso é **suficiente**,
não necessário: NP ⊄ P/poly é mais forte que O4 (pelo que se sabe, SAT ∉ P não o implica).

## Ordem sugerida
Corrigir o texto do "3,1" → passo 1 → passo 2. Passo 3 só se quiserem a linha P6 de `BASES.md` parcialmente coberta.
Nada disto altera `OPEN_MATH` de O4.
