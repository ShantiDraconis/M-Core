# HODGE — L3, B5, O5 (análise estática; nenhum molde foi compilado)

Caminhos relativos a `atk-kernel/`. Status mantidos: L3 NAO_EXISTE_NA_MATHLIB, B5 PUBLICADA_NAO_FORMALIZADA, O5 OPEN_MATH.

## 1. O que já existe
- Interface paramétrica, `KnownCases`, `MiddleCodimension`, composição: `ATK/Conditional/Hodge.lean:25-58`.
- `HodgeStructure`, `IsHodgeClass`, `puraTipo`: `ATK/L3Base.lean:62-74, 91`.
- `VariedadeProjetivaLisa`, `H2p`, `ConstrucoesHodge`, `HodgeOficial`: `ATK/HodgeOficial.lean:57-101`.
- `hodge_cl_zero_iff` (:123), `Coerente` (:137), `zero_coerente` (:162).
- `Hdg^p = V ∩ F^p`: `ATK/HodgeFiltracao.lean:96`; caso `p_g = 0`: `:108`. Toro: `ATK/HodgeToro.lean`.
- B5, parte geométrica (sequência exponencial): ausente (`BASES.md`, linha H2; `PONTES.md:39`).

## 2. Degenerescências (o ponto importante)
`ConstrucoesHodge` (`HodgeOficial.lean:88-94`) não liga `an`, `hodge` nem `cl` a `V.X`.
- **D1, enunciado VERDADEIRO por vacuidade**: `an V := ∅` dá `H2p = 0` para todo p; `HodgeOficial C` vale, e `C` é `Coerente`.
- **D2, enunciado FALSO**: `an V := ponto`, `hodge := puraTipo p`, `cl := 0`. Em p = 0, `H⁰ = ℚ ≠ 0` é de Hodge
  e não é imagem de `cl`. `C` também é `Coerente`. Basta existir uma `VariedadeProjetivaLisa` (o esquema vazio serve).
- Logo `∀ C, Coerente C → HodgeOficial C` é falso, e `∃ C, Coerente C ∧ HodgeOficial C` é verdadeiro. Nenhum dos dois diz algo sobre Hodge.
  O repo tem a equivalência com `cl = 0` (:123), mas não essas duas instâncias fechadas.
- Consequência para B5: `KnownCases (modelo C)` não é demonstrável para `C` abstrato (D2 o refuta já em p = 0).
- **D3, universo (bloqueia o portão)**: `modelo C : HodgeModel.{1,0}` (`HodgeOficial.lean:106`), mas o molde exige
  `modeloGenuino : HodgeModel.{0,0}` (`terminal-templates/HodgeModelo.lean.tpl`; `ATK/Termos.lean:400`;
  `ATK/ClosedMath.lean:30`). Como `VariedadeProjetivaLisa : Type 1`, `modelo C` não preenche `LIGACAO_L3`.
- **D4**: um `HodgeModel` com `SmoothProjective := fun _ => False` também tem o tipo pedido e prova o enunciado.
  No script lido (`scripts/universal_green.py:154-160`), a barreira é o status manual `L3 = CLOSED`. Fidelidade exige revisão humana.
- **D5**: `HodgeStructure` não impõe efetividade (`H^{q,2p−q} = 0` se q < 0 ou q > 2p). A frase de
  `HodgeFiltracao.lean:14-15` ("de Hodge sse a componente H^{0,2} se anula") só vale com essa hipótese extra.

## 3. Passos termináveis (máximo 3)

### P1 — Firewall D1/D2 (incondicional; não avança B5). ~60-90 linhas, 1 arquivo.
Fonte: definições do repo. Mathlib: `AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace`,
`singularHomologyFunctorZeroOfTotallyDisconnectedSpace` (nomes conferidos na documentação atual, não na v4.34.1).
Risco: construir a `VariedadeProjetivaLisa` vazia (instâncias de liso e imersão fechada).
```lean
-- NÃO COMPILADO; enunciados-alvo
theorem existe_coerente_verdadeira :
    ∃ C : ConstrucoesHodge, Coerente C ∧ HodgeOficial C
theorem existe_coerente_falsa :
    ∃ C : ConstrucoesHodge, Coerente C ∧ ¬ HodgeOficial C
```

### P2 — L3a: variedades em `Type` com analitificação concreta (resolve D3 e o campo `an`). ~150-250 linhas.
Fonte: Serre, GAGA (1956); critério jacobiano (Hartshorne I.5). Mathlib: `MvPolynomial`, `pderiv`, `Ideal.IsRadical`,
`Matrix.rank`, topologia quociente. Alvo: compacidade de `an`. A equivalência com `VariedadeProjetivaLisa` fica FORA.
```lean
-- NÃO COMPILADO
structure Apresentacao : Type where
  N : ℕ
  n : ℕ
  I : Ideal (MvPolynomial (Fin (N+1)) ℂ)
  homogeneo : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (N+1)) ℂ)
  radical : I.IsRadical
  lisa : ∀ x : Fin (N+1) → ℂ, x ≠ 0 → (∀ f ∈ I, MvPolynomial.eval x f = 0) →
    Module.finrank ℂ (Submodule.span ℂ
      {g : Fin (N+1) → ℂ | ∃ f ∈ I, g = fun i => MvPolynomial.eval x (MvPolynomial.pderiv i f)}) = N - n
  dim_le : n ≤ N
def Cone (A : Apresentacao) := {x : Fin (A.N+1) → ℂ // x ≠ 0 ∧ ∀ f ∈ A.I, MvPolynomial.eval x f = 0}
def mesmaReta (A : Apresentacao) : Setoid (Cone A)   -- ∃ c : ℂˣ, y = c • x  (a definir)
abbrev an (A : Apresentacao) := Quotient (mesmaReta A)
theorem compacto_an (A : Apresentacao) : CompactSpace (an A)
```
Atenção: o ideal irrelevante ou o unitário dão variedade vazia (inofensivo: a analitificação genuína também é vazia).
Depois de P2 ainda faltam `hodge` (teoria de Kähler) e `cl` (classe fundamental), sem prazo estimável aqui.
Alternativa a P2 só para D3: mudar moldes e `Models.hodge` para `.{1,0}` (poucas linhas, mas altera o contrato congelado).

### P3 — B5, p = 1: lema linear com efetividade (incondicional; corrige D5). ~30-50 linhas.
Fonte: Voisin, Hodge Theory I, §11.3. Dependências: `HodgeFiltracao.isHodgeClass_iff_filtracao` e `iSup`.
```lean
-- NÃO COMPILADO
theorem hodge11_iff {V : Type*} [AddCommGroup V] [Module ℚ V]
    (h : HodgeStructure V (2 * 1)) (ef : ∀ q : ℤ, q < 0 ∨ 2 < q → h.H q = ⊥) (v : V) :
    IsHodgeClass h v ↔ (1 : ℂ) ⊗ₜ[ℚ] v ∈ h.H 1 ⊔ h.H 2
```
Isso NÃO é Lefschetz (1,1). Depois dele, B5 em p = 1 ainda exige, sobre objetos reais:
(a) exatidão `Pic(X^an) → H²(X,ℤ) → H²(X,𝒪)` (sequência exponencial; precisa de cohomologia de feixes analíticos);
(b) o segundo mapa ser a projeção em `H^{0,2}` (Dolbeault/Hodge);
(c) GAGA: fibrado holomorfo é algébrico e vem de divisor, com `cl(D) = c₁(O(D))`.
Assumir (a)-(c) como hipóteses daria um teorema CONDICIONAL, quase uma reescrita; não recomendo como progresso.

## 4. Resto de B5 e O5
- B5 = {p = 0} + {p = 1} + {p = dim−1: Lefschetz difícil} + {p ≥ dim}. Todos dependem de `hodge` e `cl` genuínos,
  inclusive os "triviais" (p = 0 pede `cl [X_i]` gerando `H⁰`; p > dim pede anulação de `H^{2p}`).
- O5: matemática aberta. Não há passo terminável a propor; `Termos.lean:278` já dá a decomposição exata.

Ordem sugerida: P1 (barato, fecha a dúvida de vacuidade), P2, P3. Nenhum muda o status de L3, B5 ou O5.
