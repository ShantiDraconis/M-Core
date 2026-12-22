# ATK–RH — especificação material do produtor terminal

**Status:** redução lógica demonstrada; produtor de RH não construído; RH não demonstrada.

## 1. Enunciado terminal exato

Seja ξ a função xi de Riemann e Z={ρ∈ℂ:ξ(ρ)=0}. O alvo é construir, **sem usar RH ou a localização dos zeros como premissa**, um espaço de Hilbert complexo ℋ, um operador linear densamente definido H:D(H)→ℋ e uma atribuição v:Z→D(H)\{0} tais que:

(A) H é autoadjunto: H=H* com igualdade de domínios.

(B) Para cada ρ∈Z, H v(ρ) = ((ρ−1/2)/i) v(ρ).

**Teorema condicional:** (A)∧(B)⇒RH. De fato, para v≠0, a autoadjunticidade dá ⟨Hv,v⟩∈ℝ, logo ((ρ−1/2)/i)=⟨Hv,v⟩/⟨v,v⟩∈ℝ, portanto Re ρ=1/2.

(B) é precisamente o produtor material **não demonstrado**. Exigir um v para cada zero evita a falsa inferência de que representar apenas os zeros críticos seria suficiente.

## 2. Obstrução concreta ao operador anterior

Para o toro plano T², H₀=−Δ com domínio H²(T²) é autoadjunto e tem espectro {m²+n²:m,n∈ℤ}⊆[0,∞). Existem zeros não triviais de ξ com Im ρ<0 (pela conjugação dos zeros conhecidos com Im ρ>0). Se RH valesse, o autovalor exigido seria λ=Im ρ<0, impossível para H₀. Sem pressupor RH, a equação λ=(ρ−1/2)/i para um autovalor de H₀ exige λ real e não negativo, e portanto exclui todos os zeros com Im ρ<0. Logo H₀ **não pode** satisfazer (B).

Substituir H₀ por um operador com espectro de ambos os sinais elimina apenas essa obstrução de sinal; não estabelece (B).

## 3. Cuidado com construções circulares

Definir um operador diagonal com números λρ=(ρ−1/2)/i sobre uma base indexada pelos zeros não resolve o problema: tal operador diagonal será autoadjunto somente se todos esses números forem reais, exatamente a propriedade que se deseja provar. A definição não é prova.

Do mesmo modo, parametrizar os zeros num toro, helicoide ou hiperboloide não altera seus valores complexos e não produz (B).

## 4. Evidência matemática necessária para fechar (B)

Uma materialização efetiva precisa fornecer: (i) definição explícita de ℋ, D(H) e H independente da hipótese RH; (ii) prova de densidade do domínio e autoadjunticidade, não apenas simetria; (iii) construção de vρ≠0 para **cada** zero ρ; (iv) demonstração da equação de autovetor para todos eles; (v) tratamento de multiplicidades e domínio, sem invocar a conclusão como hipótese.

Um caminho alternativo seria uma identidade rigorosa de determinante/traço com ξ que prove a inclusão de todos os zeros no espectro real; essa identidade também precisaria ser provada, não postulada.

## 5. Critério exato de conclusão

`CLOSED_MATH=true` somente após (A) e (B) serem demonstrados incondicionalmente para um H concreto. Um teste numérico de matriz finita não implica (B). Não houve compilação Lean nem certificado formal da ponte neste artefato.

## 6. Estado

- `TORUS_LAPLACIAN_SELFADJOINT`: PROVEN_MATH
- `TORUS_LAPLACIAN_SPECTRAL_BRIDGE`: DISPROVEN_FOR_THIS_OPERATOR (obstrução de sinal)
- `GENERAL_SELFADJOINT_RH_REDUCTION`: PROVEN_MATH_CONDITIONAL
- `EXPLICIT_NONCIRCULAR_XI_BRIDGE`: OPEN_MATH
- `RH_UNCONDITIONAL`: NOT_PROVEN
- `LEAN_KERNEL`: NOT_EXECUTED
