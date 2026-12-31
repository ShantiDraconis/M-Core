# LEGI / LEGI-QC — mapa de arquitetura (versionado)

Fundamentação de referência do canal M-Core desde 30/12/2026 (palavras do titular, 22:31:
"A partir de agora essa é a fundamentação"). Este arquivo é um **mapa**, não uma árvore de
módulos: o código Lean fica só em `atk-kernel/ATK/LEGI/`, e só o que serve a uma folha ou subelo.

Estado: nenhum núcleo produz baixa. FINAL_ROOT_CLASSICAL 0/7, 11 folhas abertas.

## 1. Três direções lógicas

| Lógica | Direção |
|---|---|
| Direta | fundação → demonstração → testemunha |
| Inversa (LIER) | lacuna → reconstrução → testemunha |
| Genética inversa (LEGI) | estrutura geradora → expressão → identificação da lacuna |

Operadores: 𝔍 (inversão, 𝔍² = Id), 𝔊 (geração), 𝔎 = 𝔍∘𝔊∘𝔍 com 𝔎ⁿ = 𝔍∘𝔊ⁿ∘𝔍 (provado em
`ATK.LEGI.Realizacoes.K_iterate`); fibra 𝓕(y) = π⁻¹(y); uma propriedade P fatora por π se e só se
é constante nas fibras (`ATK.LEGI.fiber_reconstruction`); contração D(Tⁿx) ≤ qⁿD(x)
(`ATK.LEGI.residual_contraction`).

## 2. Rodadas da arquitetura (todas propostas, nenhuma certificada como núcleo implementado)

| Rodada | Núcleos | Conteúdo |
|---|---|---|
| Matriz universal | 30 | I lógica e genética (01–05), II numérica (06–10), III álgebra e operadores (11–15), IV geometria e análise (16–20), V dinâmica, informação, geração (21–25), VI expressão e certificação terminal (26–30); problemas 31–37 e criptografia 38 |
| LEGI-QC | 50 | + 31–50: álgebra tensorial, estados quânticos, interferência, emaranhamento, geometria adaptativa, curvatura, calibre, evolução de leis, espectros multiescala, reconstrução de dimensões, informação quântica, topologia evolutiva, simetrias, invariantes cosmológicos, transições de fundamentos, singularidades, geração de álgebras, interação entre classes, correspondência físico-matemática, certificação terminal |
| Expansões | 100, 180 | citadas pela outra frente; texto integral não recebido neste repositório |
| Expansão | 240 | 181–240: álgebra de leis, aritmética multiclasse, geometria inversa, interferência lógica, reconstrução espectral, dinâmica adaptativa, complexidade genética, meta-axiomas, extração de testemunhas, interação quântico-cósmica, geração autônoma, síntese terminal |
| Expansão | 360 | citada; texto integral não recebido |
| Expansão | 480 | 361–480: pré-axiomática, universos coexistentes, dimensões desconhecidas, leis emergentes, operadores desconhecidos, causalidade inversa, impossibilidades, invariantes ocultos, testemunhas implícitas, interação entre infinitos, transformação demonstrativa, autodescoberta |

Matriz de interação 𝕄 = (𝒯ᵢⱼ): esparsa e adaptativa; só entram pares com dependência
demonstrativa usada por um módulo que compila. Estado por núcleo: Kᵢ = (A, L, O, V, P, T, W, R, C).

Hierarquia de operadores 𝒰ₙ₊₁ = Map(𝒰ₙ, 𝒰ₙ): no Lean é o tipo de funções 𝒰ₙ → 𝒰ₙ, e a torre sem
autocontenção irrestrita é a hierarquia de universos `Type u : Type (u+1)`.

12 capacidades (480): reconstrução genética, mutação, seleção demonstrativa, emaranhamento de leis,
inversão de axiomas, expansão dimensional, extração de invariantes, cristalização demonstrativa,
refutação genética, síntese terminal (+ as da matriz anterior).

## 3. Legislação (subordinada às 205 regras e à Lei Universal de Não Circularidade)

LIER-01 inversão da direção demonstrativa · LIER-02 preservação integral dos complementos ·
LIER-03 independência entre oposição e negação · LIER-04 recuperação das dimensões residuais ·
LIER-05 geração adaptativa de operadores · LIER-06 reconstrução independente dos parâmetros ·
LIER-07 investigação simultânea de prova e refutação · LIER-08 reversibilidade das transformações
fundamentais · LIER-09 correspondência obrigatória com o problema original · LIER-10 não
circularidade da expressão terminal.

QC-001 preservação integral das estruturas · QC-002 liberdade de transformação dos fundamentos ·
QC-003 inversão da investigação lógica · QC-004 independência entre prova e refutação ·
QC-005 não circularidade universal · QC-006 independência das testemunhas terminais ·
QC-007 distinção entre classes de zeros · QC-008 integridade dos domínios e limites ·
QC-009 preservação das interações tensoriais · QC-010 correspondência físico-matemática
demonstrada · QC-011 determinação independente dos parâmetros · QC-012 certificação anterior à
integração definitiva.

## 4. Módulos Lean e a folha a que servem (pino Lean 4.35 / Mathlib 56a0058, só axiomas padrão)

| Módulo | Serve a |
|---|---|
| `ATK.LEGI.Integral` (#505) | todas, só como coordenada (Hadamard e inversa) |
| `ATK.LEGI.Residual` (#505) | BSD O6/B6, BSD O7, NS O3, Hodge B5/O5, YM O8, Beal |
| `ATK.LEGI.Correspondence` (#505) | fidelidade (Hodge B5, YM B7) |
| `ATK.LEGI.GeneticLogic` (#505) | forma de obstrução das folhas |
| `ATK.LEGI.GeneticReconstruction` (#505) | fidelidade pela fibra; RH pela contração |
| `ATK.LEGI.Spectral` (#505) | YM O8 |
| `ATK.LEGI.Arithmetic` (#505) | BSD O6/B6, BSD O7 |
| `ATK.LEGI.Terminal` (#505) | índice das 11 folhas (não altera o consumidor) |
| `ATK.LEGI.HigherOrder` (#505) | não circularidade (posto de dependência); defeito inteiro < 1 ⇒ 0 |
| `ATK.LEGI.ClosureGate` (#505) | montagem das 11 folhas no enunciado original |
| `ATK.LEGI.ResidualSynthesis` (#505) | resíduo composto; testemunha por resíduo nulo |
| `ATK.LEGI.CoupledResidual` (#505) | resíduos acoplados com contração |
| `ATK.LEGI.Realizacoes` | RH, BSD, NS, PNP, Hodge, YM, Beal: realizações, iffs com a coordenada residual, razões espectrais lim Q_k = e^{−mt}, energia de RH, profundidade de Sha |

Estrutura auxiliar, sem folha (na árvore desde 31/12, compilam no pino com o texto original do #505;
a falha anterior vinha das dependências Integral e Residual): `ATK.LEGI.Evolution` (operador evolutivo)
e `ATK.LEGI.QuantumCosmic` (interferência, anisotropia, associador).

## 5. Documentos fundadores

Os quatro documentos fundadores citados como "não abertos" não foram identificados por nome neste
repositório; ficam registrados como inacessíveis até que o nome ou o caminho seja dado.
