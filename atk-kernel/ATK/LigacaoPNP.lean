import ATK.Conditional.PvsNP
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Encoding
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-!
# ATK — Ligação L2 (parte 1): o enunciado fiel de P ≠ NP sobre as máquinas da Mathlib

`ATK.Conditional.PvsNP.ComplexityModel` é uma interface. Aqui as classes **P** e **NP** são
definidas sobre o modelo de máquina da Mathlib (`Turing.FinTM2`, máquinas de Turing de pilhas
com tempo polinomial, `Turing.TM2ComputableInPolyTime`), na forma padrão (Arora–Barak, Def. 1.13
e 2.1):

* palavras binárias `List Bool`, linguagens `Set (List Bool)`;
* `L ∈ P` ⟺ a função característica de `L` é computável por uma `FinTM2` em tempo
  `p(|w|)` para algum polinômio `p`;
* `L ∈ NP` ⟺ existem `V ∈ P` e um polinômio `q` com
  `w ∈ L ⟺ ∃ c, |c| ≤ q(|w|) ∧ ⟨w, c⟩ ∈ V`, onde `⟨w, c⟩` duplica cada bit de `w`, põe o
  separador `01` e depois `c` (codificação de pares sem ambiguidade);
* `PneNP : classeP ≠ classeNP`.

Testes de sanidade com máquinas construídas e verificadas passo a passo (`apagaEscreve`):
`∅ ∈ P`, `todas as palavras ∈ P`, `∅ ∈ NP`, `todas ∈ NP`; a codificação de pares é injetiva
(`par_injective`).

**Parte 2** (`ATK.ComposicaoTM2`, `ATK.ModeloPNP`): composição de máquinas `FinTM2` em tempo
polinomial, `P ⊆ NP`, reduções de Karp com P fechada por elas, SAT e a instância
`ComplexityModel` (`ATK.ModeloPNP.modeloPNP`), com `PneNP modeloPNP ↔ PneNP` por definição.

Nada aqui decide P vs NP. **CLOSED_MATH continua false.**
-/

namespace ATK.LigacaoPNP

open Turing Computability StateTransition

/-- Palavras binárias. -/
abbrev Palavra := List Bool

/-- Linguagens. -/
abbrev Linguagem := Set Palavra

/-- Codificação das palavras na fita (alfabeto `Bool`, identidade). -/
def cod : Palavra → List Bool := id

end ATK.LigacaoPNP

namespace MCore.Frontier
open Turing Computability StateTransition ATK.LigacaoPNP

theorem natural_budget_exists (n t : ℕ) : ∃ k : ℕ, 1+t ≤ (n+2)^k := by
  use t
  have h : ∀ m : ℕ, 1+m ≤ (2:ℕ)^m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      omega
  exact (h t).trans (Nat.pow_le_pow_left (by omega) _)

def exponentBudget (n t : ℕ) : ℕ := Nat.find (natural_budget_exists n t)

theorem exponentBudget_spec (n t : ℕ) : 1+t ≤ (n+2)^(exponentBudget n t) :=
  Nat.find_spec (natural_budget_exists n t)

theorem exponentBudget_le_iff (n t K : ℕ) :
    exponentBudget n t ≤ K ↔ 1+t ≤ (n+2)^K := by
  constructor
  · intro h
    exact (exponentBudget_spec n t).trans (Nat.pow_le_pow_right (by omega) h)
  · exact Nat.find_min' (natural_budget_exists n t)

def tolerance (n t : ℕ) : ℚ := 1/((exponentBudget n t : ℚ)+1)

theorem tolerance_pos (n t : ℕ) : 0 < tolerance n t := by
  unfold tolerance
  positivity

theorem tolerance_threshold (n t K : ℕ) :
    1/((K:ℚ)+1) ≤ tolerance n t ↔ 1+t ≤ (n+2)^K := by
  unfold tolerance
  rw [← exponentBudget_le_iff]
  have hp : 0 < (K:ℚ)+1 := by positivity
  have hq : 0 < (exponentBudget n t:ℚ)+1 := by positivity
  rw [div_le_div_iff₀ hp hq]
  norm_num

/-- Absorb every natural-coefficient polynomial into a single exact shifted power,
    including input lengths 0 and 1 and the extra unit in the running time. -/
theorem polynomial_shifted_power (p : Polynomial ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, 1+p.eval n ≤ (n+2)^K := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨K,hK⟩ := hp
    obtain ⟨L,hL⟩ := hq
    refine ⟨max K L+1, fun n => ?_⟩
    have h1 := (hK n).trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_left K L))
    have h2 := (hL n).trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_right K L))
    rw [Polynomial.eval_add,pow_succ]
    calc
      1 + (Polynomial.eval n p + Polynomial.eval n q) ≤
          (n+2)^(max K L)+(n+2)^(max K L) := by omega
      _ ≤ (n+2)^(max K L)*(n+2) := by
        rw [← two_mul, mul_comm 2]
        exact Nat.mul_le_mul_left _ (by omega)
  | monomial k a =>
    refine ⟨a+k, fun n => ?_⟩
    rw [Polynomial.eval_monomial,pow_add]
    have ha : a+1 ≤ (n+2)^a := by
      have h : ∀ m : ℕ, m+1 ≤ 2^m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ]; omega
      exact (h a).trans (Nat.pow_le_pow_left (by omega) _)
    have hn : n^k ≤ (n+2)^k := Nat.pow_le_pow_left (by omega) _
    have hpos : 1 ≤ (n+2)^k := Nat.one_le_pow _ _ (by omega)
    calc
      1+a*n^k ≤ (a+1)*(n+2)^k := by
        rw [add_mul,one_mul]
        exact Nat.add_le_add hpos (Nat.mul_le_mul_left a hn) |>.trans (by omega)
      _ ≤ (n+2)^a*(n+2)^k := Nat.mul_le_mul_right _ ha

/-- The actual halting-step witness supplied by a total FinTM2 decider. -/
def runtime {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (w : Palavra) : ℕ :=
  (A.outputsFun w).steps

def machineTolerance {χ : Palavra → Bool} (A : TM2Computable cod encodeBool χ) (w : Palavra) : ℚ :=
  tolerance w.length (runtime A w)

theorem polytime_iff_machine_tolerance (χ : Palavra → Bool) :
    Nonempty (TM2ComputableInPolyTime cod encodeBool χ) ↔
    ∃ A : TM2Computable cod encodeBool χ, ∃ K : ℕ,
      ∀ w, 1/((K:ℚ)+1) ≤ machineTolerance A w := by
  constructor
  · rintro ⟨A⟩
    obtain ⟨K,hK⟩ := polynomial_shifted_power A.time
    let B := A.toTM2ComputableInTime.toTM2Computable
    refine ⟨B,K,fun w => ?_⟩
    apply (tolerance_threshold _ _ _).2
    have ht := (A.outputsFun w).steps_le_m
    change (A.outputsFun w).steps ≤ A.time.eval w.length at ht
    change 1+(A.outputsFun w).steps ≤ (w.length+2)^K
    exact (Nat.add_le_add_left ht 1).trans (hK w.length)
  · rintro ⟨A,K,hA⟩
    refine ⟨{
      toTM2ComputableAux := A.toTM2ComputableAux
      time := (Polynomial.X+2)^K
      outputsFun := fun w => ⟨A.outputsFun w,?_⟩ }⟩
    have h := (tolerance_threshold w.length (runtime A w) K).mp (hA w)
    have ht : runtime A w ≤ (w.length+2)^K := (Nat.le_add_left _ _).trans h
    simpa [cod,runtime] using ht

end MCore.Frontier

namespace ATK.LigacaoPNP
open Turing Computability StateTransition

/-- `L ∈ P`: a função característica é computável em tempo polinomial por uma `FinTM2`. -/
def EmP (L : Linguagem) : Prop :=
  ∃ χ : Palavra → Bool, (∀ w, w ∈ L ↔ χ w = true) ∧
    Nonempty (TM2ComputableInPolyTime cod encodeBool χ)


/-- Native class P, using the exact rational tolerance of a single total FinTM2 decider.
    The threshold 1/(K+1) is positive and independent of the input word. -/
def EmPQ (L : Linguagem) : Prop :=
  ∃ χ : Palavra → Bool, (∀ w, w ∈ L ↔ χ w = true) ∧
    ∃ A : TM2Computable cod encodeBool χ, ∃ K : ℕ,
      ∀ w, 1/((K:ℚ)+1) ≤ MCore.Frontier.machineTolerance A w

/-- Faithfulness to the literal previous polynomial-time definition. -/
theorem emPClassical_iff (L : Linguagem) : EmP L ↔ EmPQ L := by
  unfold EmP EmPQ
  exact exists_congr fun χ => and_congr_right fun _ => MCore.Frontier.polytime_iff_machine_tolerance χ

/-- Par `⟨w, c⟩`: bits de `w` duplicados, separador `01`, depois `c`. -/
def par (w c : Palavra) : Palavra := (w.flatMap fun b => [b, b]) ++ [false, true] ++ c

/-- `L ∈ NP`: verificador em P e certificados de tamanho polinomial. -/
def EmNP (L : Linguagem) : Prop :=
  ∃ V : Linguagem, EmP V ∧ ∃ q : Polynomial ℕ,
    ∀ w, w ∈ L ↔ ∃ c : Palavra, c.length ≤ q.eval w.length ∧ par w c ∈ V

/-- A classe P. -/
def classeP : Set Linguagem := {L | EmP L}

/-- A classe NP. -/
def classeNP : Set Linguagem := {L | EmNP L}

/-- **O enunciado fiel**: P ≠ NP. -/
def PneNP : Prop := classeP ≠ classeNP

/-- Literal previous NP class, using the previous P predicate. -/
def EmNPClassical (L : Linguagem) : Prop :=
  ∃ V : Linguagem, EmP V ∧ ∃ q : Polynomial ℕ,
    ∀ w, w ∈ L ↔ ∃ c : Palavra, c.length ≤ q.eval w.length ∧ par w c ∈ V

theorem emNPClassical_iff (L : Linguagem) : EmNPClassical L ↔ EmNP L := by
  exact Iff.rfl

def classePClassical : Set Linguagem := {L | EmP L}
def classeNPClassical : Set Linguagem := {L | EmNPClassical L}
def PneNPClassical : Prop := classePClassical ≠ classeNPClassical

theorem classePClassical_eq : classePClassical = classeP := by
  rfl

theorem classeNPClassical_eq : classeNPClassical = classeNP := by
  ext L
  exact emNPClassical_iff L

theorem pneNPClassical_iff : PneNPClassical ↔ PneNP := by
  unfold PneNPClassical PneNP
  rw [classePClassical_eq, classeNPClassical_eq]

/-! ### A codificação de pares é injetiva -/

theorem par_injective_aux :
    ∀ (w₁ w₂ c₁ c₂ : Palavra), par w₁ c₁ = par w₂ c₂ → w₁ = w₂ ∧ c₁ = c₂
  | [], [], c₁, c₂, h => by simpa [par] using h
  | [], b :: w₂, c₁, c₂, h => by cases b <;> simp [par] at h
  | b :: w₁, [], c₁, c₂, h => by cases b <;> simp [par] at h
  | a :: w₁, b :: w₂, c₁, c₂, h => by
      simp only [par, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        List.cons.injEq] at h
      obtain ⟨hab, -, h⟩ := h
      have := par_injective_aux w₁ w₂ c₁ c₂ (by simpa [par] using h)
      exact ⟨by rw [hab, this.1], this.2⟩

/-- `⟨w₁, c₁⟩ = ⟨w₂, c₂⟩ ⇒ w₁ = w₂ ∧ c₁ = c₂`. -/
theorem par_injective {w₁ w₂ c₁ c₂ : Palavra} (h : par w₁ c₁ = par w₂ c₂) :
    w₁ = w₂ ∧ c₁ = c₂ :=
  par_injective_aux w₁ w₂ c₁ c₂ h

/-! ### Uma máquina construída: apaga a entrada e escreve `b` -/

open Turing.TM2.Stmt in
/-- Máquina de uma pilha: desempilha até esvaziar e então escreve `b`. -/
abbrev apagaEscreve (b : Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ := pop () (fun _ o => o.isSome) (branch id (goto fun _ => ()) (push () (fun _ => b) halt))

/-- Configuração com rótulo `l`, estado `s` e pilha `w`. -/
def cfg (b : Bool) (l : Option Unit) (s : Bool) (w : List Bool) : (apagaEscreve b).Cfg :=
  ⟨l, s, fun _ => w⟩

theorem update_unit (S : Unit → List Bool) (v : List Bool) :
    Function.update S () v = fun _ => v := by
  funext k
  cases k
  simp

theorem step_cons (b : Bool) (s a : Bool) (w : List Bool) :
    (apagaEscreve b).step (cfg b (some ()) s (a :: w)) = some (cfg b (some ()) true w) := by
  simp only [FinTM2.step, cfg, apagaEscreve, TM2.step, TM2.stepAux]
  simp only [List.head?_cons, Option.isSome_some, List.tail_cons, id, Bool.cond_true]
  congr 2

theorem step_nil (b : Bool) (s : Bool) :
    (apagaEscreve b).step (cfg b (some ()) s []) = some (cfg b none false [b]) := by
  simp only [FinTM2.step, cfg, apagaEscreve, TM2.step, TM2.stepAux]
  simp only [List.head?_nil, Option.isSome_none, List.tail_nil, id, Bool.cond_false]
  congr 2

theorem iterate_apaga (b : Bool) :
    ∀ (w : List Bool) (s : Bool),
      (flip bind (apagaEscreve b).step)^[w.length + 1] (some (cfg b (some ()) s w)) =
        some (cfg b none false [b])
  | [], s => by
      rw [List.length_nil, zero_add, Function.iterate_one]
      exact step_nil b s
  | a :: w, s => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h1 : flip bind (apagaEscreve b).step (some (cfg b (some ()) s (a :: w))) =
          some (cfg b (some ()) true w) := step_cons b s a w
      rw [h1]
      exact iterate_apaga b w true

theorem initList_apaga (b : Bool) (w : List Bool) :
    initList (apagaEscreve b) w = cfg b (some ()) false w := by
  simp only [initList, cfg]
  congr

theorem haltList_apaga (b : Bool) :
    haltList (apagaEscreve b) [b] = cfg b none false [b] := by
  simp only [haltList, cfg]
  congr

/-- A função constante `b` é computável em tempo `n + 1`. -/
noncomputable def constComputavel (b : Bool) :
    TM2ComputableInPolyTime cod encodeBool (fun _ : Palavra => b) where
  tm := apagaEscreve b
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun w :=
    { steps := w.length + 1
      evals_in_steps := by
        have hin : List.map (Equiv.refl Bool).invFun (cod w) = w := by
          simp [cod]
        have hout : List.map (Equiv.refl Bool).invFun (encodeBool b) = [b] := by
          simp [encodeBool]
        rw [hin, hout, initList_apaga, Option.map_some, haltList_apaga]
        exact iterate_apaga b w false
      steps_le_m := by simp [cod] }

/-- `∅ ∈ P`. -/
theorem vazio_em_P : (∅ : Linguagem) ∈ classeP :=
  ⟨fun _ => false, fun w => by simp, ⟨constComputavel false⟩⟩

/-- `∅ ∈ P`. -/
theorem vazio_em_PQ : (∅ : Linguagem) ∈ classeP := by
  first
  | exact vazio_em_P
  | (apply vazio_em_P <;> assumption)

/-- Todas as palavras `∈ P`. -/
theorem univ_em_P : (Set.univ : Linguagem) ∈ classeP :=
  ⟨fun _ => true, fun w => by simp, ⟨constComputavel true⟩⟩

/-- Todas as palavras `∈ P`. -/
theorem univ_em_PQ : (Set.univ : Linguagem) ∈ classeP := by
  first
  | exact univ_em_P
  | (apply univ_em_P <;> assumption)

/-- `∅ ∈ NP` (verificador vazio). -/
theorem vazio_em_NP : (∅ : Linguagem) ∈ classeNP :=
  ⟨∅, vazio_em_P, 0, fun w => by simp⟩

/-- Todas as palavras `∈ NP` (verificador que aceita tudo, certificado vazio). -/
theorem univ_em_NP : (Set.univ : Linguagem) ∈ classeNP :=
  ⟨Set.univ, univ_em_P, 0, fun w => by simp⟩

end ATK.LigacaoPNP

#print axioms ATK.LigacaoPNP.par_injective_aux
#print axioms ATK.LigacaoPNP.par_injective
#print axioms ATK.LigacaoPNP.update_unit
#print axioms ATK.LigacaoPNP.step_cons
#print axioms ATK.LigacaoPNP.step_nil
#print axioms ATK.LigacaoPNP.iterate_apaga
#print axioms ATK.LigacaoPNP.initList_apaga
#print axioms ATK.LigacaoPNP.haltList_apaga
#print axioms ATK.LigacaoPNP.vazio_em_P
#print axioms ATK.LigacaoPNP.univ_em_P
#print axioms ATK.LigacaoPNP.vazio_em_NP
#print axioms ATK.LigacaoPNP.univ_em_NP
#print axioms ATK.LigacaoPNP.constComputavel

#print axioms ATK.LigacaoPNP.emPClassical_iff

#print axioms ATK.LigacaoPNP.emNPClassical_iff
#print axioms ATK.LigacaoPNP.pneNPClassical_iff
