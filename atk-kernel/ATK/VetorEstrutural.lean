import ATK.IndeterminacyStates

/-!
# Lei Universal de Integridade Vetorial: zeros com vetor estrutural

Um zero de uma obrigação do M-Core não é o escalar `0` isolado. É o objeto `f` ao longo do filtro `l`
junto com o vetor

  `V = (v, D, C, S, O, L, U, M, R, Λ, K, I, E)`.

* Cada componente proposicional é carregado como `Evidencia P`: `provada h`, `refutada h` ou
  `indeterminada`. No caso indeterminado a proposição `P` continua no tipo, então o enunciado e a
  condição de resolução (provar `P` ou `¬ P`) ficam preservados e nenhum valor é inventado.
* `Λ` (`comportamento`) é um estado de `ATK.IndeterminacyStates.Estado7`, com a prova de `Comporta`.
* A projeção escalar `VetorZero.projecao` só existe com a prova de `f → 0` e fica vinculada a ela.
* `VetorTerminal` acrescenta `E`: o enunciado original, a equivalência demonstrada com a anulação do
  defeito (`correspondencia`) e a evidência do enunciado.

Nada aqui resolve obrigação alguma: no vetor de uma obrigação aberta, `E` é `indeterminada`.
O lado JSON da mesma lei está em `atk-kernel/mcnf/vetor_estrutural.py`.
-/

open Filter Topology

namespace ATK.VetorEstrutural

open ATK.IndeterminacyStates

/-- Evidência de um componente: provada, refutada ou indeterminada. A proposição fica no tipo. -/
inductive Evidencia (P : Prop) : Type where
  | indeterminada : Evidencia P
  | provada (h : P) : Evidencia P
  | refutada (h : ¬ P) : Evidencia P

namespace Evidencia

/-- Projeção da evidência para o registro (o mesmo vocabulário do JSON). -/
def estado {P : Prop} : Evidencia P → String
  | .indeterminada => "indeterminada"
  | .provada _ => "provada"
  | .refutada _ => "refutada"

/-- Transporte por equivalência demonstrada: o estado da evidência não muda. -/
def transporte {P Q : Prop} (e : P ↔ Q) : Evidencia P → Evidencia Q
  | .indeterminada => .indeterminada
  | .provada h => .provada (e.mp h)
  | .refutada h => .refutada (fun q => h (e.mpr q))

theorem estado_transporte {P Q : Prop} (e : P ↔ Q) (x : Evidencia P) :
    (transporte e x).estado = x.estado := by
  cases x <;> rfl

end Evidencia

/-- Componente `C`: classe numérica do objeto. -/
inductive Classe where
  | natural
  | inteiro
  | racional
  | real
  | realEstendido
  | naturalEstendido
  | complexo
  | proposicional
  deriving DecidableEq, Repr

/-- Componente descrito por uma proposição e sua evidência (usado em `M`, `R`, `K`, `I`). -/
structure Componente where
  descricao : String
  enunciado : Prop
  evidencia : Evidencia enunciado

/-- Vetor estrutural de um zero: o objeto é `f` ao longo de `l`, e o valor-alvo é `0`. -/
structure VetorZero {ι : Type*} (f : ι → ℝ) (l : Filter ι) where
  /-- `v`: a anulação do objeto, `f → 0` ao longo de `l`. -/
  alvo : Evidencia (Tendsto f l (𝓝 0))
  /-- `D`: domínio onde `f` vive eventualmente. -/
  D : Set ℝ
  dominio : Evidencia (∀ᶠ i in l, f i ∈ D)
  /-- `C`: classe numérica. -/
  C : Classe
  /-- `S`: sinal (não negatividade eventual). -/
  sinal : Evidencia (∀ᶠ i in l, 0 ≤ f i)
  /-- `O`: orientação (aproximação estritamente positiva). -/
  orientacao : Evidencia (∀ᶠ i in l, 0 < f i)
  /-- `L`: cota inferior. -/
  L : ℝ
  cotaInferior : Evidencia (∀ᶠ i in l, L ≤ f i)
  /-- `U`: cota superior. -/
  U : ℝ
  cotaSuperior : Evidencia (∀ᶠ i in l, f i ≤ U)
  /-- `M`: multiplicidade. -/
  M : Componente
  /-- `R`: resíduo. -/
  R : Componente
  /-- `Λ`: comportamento assintótico, com a semântica de `Estado7`. -/
  comportamento : Estado7
  comporta : Comporta l f comportamento
  /-- `K`: operador que produz o objeto. -/
  K : Componente
  /-- `I`: invariante. -/
  I : Componente

namespace VetorZero

variable {ι : Type*} {f : ι → ℝ} {l : Filter ι}

/-- Projeção escalar: só existe com a prova de `f → 0`. -/
def projecao (_V : VetorZero f l) (_h : Tendsto f l (𝓝 0)) : ℝ := 0

/-- A projeção fica vinculada ao vetor: é o limite do objeto. -/
theorem projecao_vinculada (V : VetorZero f l) (h : Tendsto f l (𝓝 0)) :
    Tendsto f l (𝓝 (V.projecao h)) := h

/-- Se `Λ = zero`, a anulação vem da semântica de `Comporta`. -/
theorem anulacao_de_comportamento (V : VetorZero f l) (h : V.comportamento = Estado7.zero) :
    Tendsto f l (𝓝 0) := by
  have hc := V.comporta
  rw [h] at hc
  exact hc

end VetorZero

/-- Vetor terminal: `E` liga o vetor ao enunciado original por equivalência demonstrada. -/
structure VetorTerminal {ι : Type*} (f : ι → ℝ) (l : Filter ι) extends VetorZero f l where
  /-- O enunciado original do problema. -/
  original : Prop
  /-- Correspondência demonstrada: o enunciado original equivale à anulação do defeito. -/
  correspondencia : original ↔ Tendsto f l (𝓝 0)
  /-- `E`: evidência do enunciado original. -/
  E : Evidencia original

namespace VetorTerminal

variable {ι : Type*} {f : ι → ℝ} {l : Filter ι}

/-- Certificação: a anulação demonstrada do defeito original prova o enunciado original. -/
theorem certifica (V : VetorTerminal f l) (h : Tendsto f l (𝓝 0)) : V.original :=
  V.correspondencia.mpr h

/-- A evidência do alvo, transportada pela correspondência, é uma evidência do enunciado original. -/
def evidenciaOriginal (V : VetorTerminal f l) : Evidencia V.original :=
  Evidencia.transporte V.correspondencia.symm V.alvo

end VetorTerminal

end ATK.VetorEstrutural
