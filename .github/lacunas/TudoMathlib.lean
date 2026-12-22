/-
  TudoMathlib.lean: cole tudo em https://live.lean-lang.org (usa so Mathlib).
  Reune MCNF, Indeterminados, Lib, B01, B02 e DependenciaModelo. NAO COMPILADO.
  As definicoes de Hodge, BSD e Yang-Mills sao copias de atk-kernel/ATK/Conditional no main;
  um OK aqui vale para essas copias, nao substitui compilar contra o ATK.
-/
import Mathlib

-- ================= Parte1_MCNF =================
section

/-
  SPDX-License-Identifier: CC0-1.0
MCNF: estados, nulos tipados, vetores de familias e derivacoes.
Lean 4 puro (sem Mathlib), sem `axiom` e sem `sorry`.
Classe: ferramenta (algebra conhecida). Nao demonstra nenhum produtor.
-/
namespace MCNF

inductive Estado | verdadeiro | falso | indeterminado
  deriving DecidableEq, Repr

namespace Estado
def nao : Estado → Estado
  | verdadeiro => falso
  | falso => verdadeiro
  | indeterminado => indeterminado

def conj : Estado → Estado → Estado
  | falso, _ => falso
  | _, falso => falso
  | verdadeiro, verdadeiro => verdadeiro
  | _, _ => indeterminado

def disj : Estado → Estado → Estado
  | verdadeiro, _ => verdadeiro
  | _, verdadeiro => verdadeiro
  | falso, falso => falso
  | _, _ => indeterminado

theorem conj_comm (a b : Estado) : conj a b = conj b a := by
  cases a <;> cases b <;> rfl
theorem conj_assoc (a b c : Estado) : conj (conj a b) c = conj a (conj b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem nao_nao (a : Estado) : nao (nao a) = a := by
  cases a <;> rfl
theorem de_morgan (a b : Estado) : nao (conj a b) = disj (nao a) (nao b) := by
  cases a <;> cases b <;> rfl
theorem conj_verdadeiro (a b : Estado) :
    conj a b = verdadeiro ↔ a = verdadeiro ∧ b = verdadeiro := by
  cases a <;> cases b <;> simp [conj]

def todos (l : List Estado) : Estado := l.foldr conj verdadeiro

theorem todos_verdadeiro (l : List Estado) :
    todos l = verdadeiro ↔ ∀ x ∈ l, x = verdadeiro := by
  induction l with
  | nil => simp [todos]
  | cons a l ih =>
    have h : todos (a :: l) = conj a (todos l) := rfl
    rw [h, conj_verdadeiro, ih, List.forall_mem_cons]
end Estado

/-! ## Nulos tipados: a causa nunca e apagada -/

inductive Nulo
  | arquivoAusente | naoAvaliado | semFerramenta | semRegistro
  | provaPendente | modeloPendente | valorNaoCalculado
  deriving DecidableEq, Repr

inductive Talvez (α : Type) | valor (a : α) | nulo (causas : List Nulo)

namespace Talvez
variable {α : Type}

def junta (op : α → α → α) : Talvez α → Talvez α → Talvez α
  | valor a, valor b => valor (op a b)
  | nulo x, valor _ => nulo x
  | valor _, nulo y => nulo y
  | nulo x, nulo y => nulo (x ++ y)

theorem junta_assoc (op : α → α → α) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (x y z : Talvez α) : junta op (junta op x y) z = junta op x (junta op y z) := by
  cases x <;> cases y <;> cases z <;> simp [junta, assoc, List.append_assoc]

/-- O `null` comum: esquece a causa. -/
def esquecer : Talvez α → Option α
  | valor a => some a
  | nulo _ => none

/-- Causas diferentes viram o mesmo `none`: a informacao se perde. -/
theorem esquecer_nao_injetiva :
    esquecer (nulo [.arquivoAusente] : Talvez α) = esquecer (nulo [.provaPendente]) ∧
    (nulo [.arquivoAusente] : Talvez α) ≠ nulo [.provaPendente] := by
  refine ⟨rfl, ?_⟩
  intro h
  injection h with h'
  exact absurd h' (by decide)
end Talvez

/-! ## Vetores das familias e derivacoes -/

def Vetor (n : Nat) := Fin n → Int

namespace Vetor
variable {n : Nat}
def zero : Vetor n := fun _ => 0
def soma (a b : Vetor n) : Vetor n := fun k => a k + b k
def prod (a b : Vetor n) : Vetor n := fun k => a k * b k
def base (i : Fin n) : Vetor n := fun k => if i = k then 1 else 0

theorem base_idem (i : Fin n) : prod (base i) (base i) = base i := by
  funext k
  by_cases h : i = k <;> simp [prod, base, h]

theorem base_ortogonal (i j : Fin n) (hij : i ≠ j) : prod (base i) (base j) = zero := by
  funext k
  by_cases h : i = k
  · have hj : j ≠ k := fun hj => hij (h.trans hj.symm)
    simp [prod, base, zero, hj]
  · simp [prod, base, zero, h]

/-- Toda operacao que obedece Leibniz anula as constantes de base. -/
theorem derivada_base (d : Vetor n → Vetor n)
    (leibniz : ∀ a b, d (prod a b) = soma (prod (d a) b) (prod a (d b)))
    (i : Fin n) : d (base i) = zero := by
  funext k
  have h := congrFun (leibniz (base i) (base i)) k
  rw [base_idem] at h
  simp only [soma, prod] at h
  show d (base i) k = 0
  by_cases hik : i = k
  · have h1 : base i k = 1 := by simp [base, hik]
    rw [h1, Int.mul_one, Int.one_mul] at h
    omega
  · have h0 : base i k = 0 := by simp [base, hik]
    rw [h0, Int.mul_zero, Int.zero_mul] at h
    omega
end Vetor

/-! ## OPEN_MATH calculado -/

def openMath (l : List Estado) : Bool := decide (Estado.todos l ≠ .verdadeiro)

theorem openMath_false_iff (l : List Estado) :
    openMath l = false ↔ ∀ x ∈ l, x = .verdadeiro := by
  simp [openMath, Estado.todos_verdadeiro]

/-- Estado registrado hoje: sete linhas sem portao certificado. -/
def estadoAtual : List Estado := List.replicate 7 .indeterminado

theorem openMath_atual : openMath estadoAtual = true := by decide

end MCNF

#print axioms MCNF.Estado.todos_verdadeiro
#print axioms MCNF.Talvez.junta_assoc
#print axioms MCNF.Talvez.esquecer_nao_injetiva
#print axioms MCNF.Vetor.derivada_base
#print axioms MCNF.openMath_false_iff
#print axioms MCNF.openMath_atual

end

-- ================= Parte2_Indeterminados =================
section

/-
  SPDX-License-Identifier: CC0-1.0
  Extensao de `Indet` (repositorio The-Algebra-of-Ideterminate-I, ramo indet-adaptadores):
  um unico `I` passa a ser uma familia de constantes distintas.
  NAO COMPILADO.
-/

namespace IndetFamilia

/-- As sete formas classicas e `polo` (a / 0 com a ≠ 0). -/
inductive Forma
  | zeroSobreZero | infSobreInf | zeroVezesInf | infMenosInf
  | zeroElevZero | umElevInf | infElevZero | polo
  deriving DecidableEq, Repr

/-- Prioridade: ESCOLHA DE PROJETO, troque se a sua teoria pedir outra. -/
def Forma.posto : Forma → ℕ
  | .zeroSobreZero => 7 | .infSobreInf => 6 | .zeroVezesInf => 5 | .infMenosInf => 4
  | .zeroElevZero => 3 | .umElevInf => 2 | .infElevZero => 1 | .polo => 0

def junta (f g : Forma) : Forma := if f.posto ≤ g.posto then g else f

theorem junta_comm (f g : Forma) : junta f g = junta g f := by
  cases f <;> cases g <;> rfl

theorem junta_assoc (f g h : Forma) : junta (junta f g) h = junta f (junta g h) := by
  cases f <;> cases g <;> cases h <;> rfl

theorem junta_idem (f : Forma) : junta f f = f := by
  cases f <;> rfl

/-- Um numero e um valor determinado ou uma das constantes. -/
inductive Num (α : Type*)
  | val : α → Num α
  | ind : Forma → Num α
  deriving DecidableEq

namespace Num
variable {α : Type*}

def opera (op : α → α → α) : Num α → Num α → Num α
  | val a, val b => val (op a b)
  | ind f, val _ => ind f
  | val _, ind g => ind g
  | ind f, ind g => ind (junta f g)

instance [Add α] : Add (Num α) := ⟨opera (· + ·)⟩
instance [Mul α] : Mul (Num α) := ⟨opera (· * ·)⟩

def div [Zero α] [Div α] [DecidableEq α] : Num α → Num α → Num α
  | val a, val b =>
      if b = 0 then (if a = 0 then ind .zeroSobreZero else ind .polo) else val (a / b)
  | ind f, val _ => ind f
  | val _, ind g => ind g
  | ind f, ind g => ind (junta f g)

/-- Um valor determinado nunca e igual a uma constante indeterminada. -/
theorem val_ne_ind (a : α) (f : Forma) : (val a : Num α) ≠ ind f := nofun

/-- Constantes de formas diferentes sao diferentes. -/
theorem ind_inj {f g : Forma} (h : (ind f : Num α) = ind g) : f = g := by
  injection h

theorem add_comm' [AddCommMonoid α] (x y : Num α) : x + y = y + x := by
  cases x <;> cases y <;> show opera _ _ _ = opera _ _ _ <;>
    simp [opera, add_comm, junta_comm]

theorem add_assoc' [AddCommMonoid α] (x y z : Num α) : x + y + z = x + (y + z) := by
  cases x <;> cases y <;> cases z <;>
    show opera _ (opera _ _ _) _ = opera _ _ (opera _ _ _) <;>
    simp [opera, add_assoc, junta_assoc]

/-- `0 * I ≠ 0`: por isso a estrutura nao e um anel. -/
theorem zero_mul_ind [MulZeroClass α] (f : Forma) :
    (val 0 : Num α) * ind f = ind f := rfl

theorem zero_div_zero [Zero α] [Div α] [DecidableEq α] :
    div (val 0 : Num α) (val 0) = ind .zeroSobreZero := by
  simp [div]

end Num
end IndetFamilia

end

-- ================= Parte3_Lib =================
section

/-
  Biblioteca de nulos: relacoes entre os modos de zero. NAO COMPILADO.
  Classe: ferramenta (fatos conhecidos da Mathlib).
-/

open Filter Topology Set

namespace BibliotecaNulos

theorem exato_le : (pure 0 : Filter ℝ) ≤ 𝓝 0 := pure_le_nhds 0

theorem mais_menos_disjuntos : Disjoint (𝓝[<] (0 : ℝ)) (𝓝[>] 0) :=
  Filter.disjoint_of_disjoint_of_mem
    (Set.disjoint_left.2 fun _ (h1 : _ < (0 : ℝ)) (h2 : (0 : ℝ) < _) => lt_asymm h1 h2)
    self_mem_nhdsWithin self_mem_nhdsWithin

theorem furado_eq : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
  rw [← nhdsWithin_union, Set.Iio_union_Ioi]

/-- `0/0` realiza qualquer limite: nao existe um valor unico compativel com todos. -/
theorem zero_sobre_zero_realiza_todo_L (L : ℝ) :
    Tendsto (fun x : ℝ => L * x / x) (𝓝[≠] 0) (𝓝 L) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (mul_div_cancel_right₀ L hx).symm

theorem lixo_div (a : ℝ) : a / 0 = 0 := div_zero a
theorem lixo_log : Real.log 0 = 0 := Real.log_zero
theorem lixo_sqrt : Real.sqrt (-1) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
theorem lixo_sinf : sInf (∅ : Set ℝ) = 0 := Real.sInf_empty
theorem lixo_natsub : (2 : ℕ) - 3 = 0 := rfl
theorem lixo_integral {f : ℝ → ℝ} (h : ¬ MeasureTheory.Integrable f) : ∫ x, f x = 0 :=
  MeasureTheory.integral_undef h

end BibliotecaNulos

end

-- ================= Parte6_B01 (Mathlib) =================
section

open Filter Topology

namespace ATKNulos

inductive Mark where
  | pure | pos | neg | deg | pi
deriving DecidableEq, Repr, Fintype

def combine (a b : Mark) : Mark :=
  if a = Mark.pure then b
  else if b = Mark.pure then a
  else if a = Mark.pi then Mark.pi
  else if b = Mark.pi then Mark.pi
  else if a = Mark.deg then Mark.deg
  else if b = Mark.deg then Mark.deg
  else if a = Mark.pos then
    if b = Mark.pos then Mark.pos else Mark.deg
  else
    if b = Mark.neg then Mark.neg else Mark.deg

structure B01 where
  val : Bool
  mark : Mark
deriving DecidableEq, Repr, Fintype

def powB01 (a b : B01) : B01 :=
  { val := (!b.val || a.val), mark := combine a.mark b.mark }

def distB (a b : B01) : Nat :=
  if a = b then 0
  else if a.val = b.val then 1
  else 2

def TendsWeak (seq : Nat → B01) (lim : B01) : Prop :=
  ∃ N, ∀ n, N ≤ n → (seq n).val = lim.val

def TendsStrong (seq : Nat → B01) (lim : B01) : Prop :=
  ∃ N, ∀ n, N ≤ n → seq n = lim

def altSeq (n : Nat) : B01 :=
  if n % 2 = 0 then ⟨true, Mark.pos⟩ else ⟨true, Mark.neg⟩

theorem valPow (a b : B01) : (powB01 a b).val = (!b.val || a.val) := rfl
theorem markPow (a b : B01) : (powB01 a b).mark = combine a.mark b.mark := rfl

theorem marcaNaoAlteraValor (a b c d : B01) (h1 : a.val = c.val) (h2 : b.val = d.val) :
    (powB01 a b).val = (powB01 c d).val := by
  rw [valPow, valPow, h1, h2]

theorem combineComm (a b : Mark) : combine a b = combine b a := by
  cases a <;> cases b <;> rfl
theorem combineAssoc (a b c : Mark) : combine (combine a b) c = combine a (combine b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem combineIdem (a : Mark) : combine a a = a := by cases a <;> rfl
theorem combinePureLeft (m : Mark) : combine Mark.pure m = m := rfl
theorem combinePureRight (m : Mark) : combine m Mark.pure = m := by cases m <;> rfl

theorem exTruePosFalseNeg :
    powB01 ⟨true, Mark.pos⟩ ⟨false, Mark.neg⟩ = ⟨true, Mark.deg⟩ := rfl
theorem exFalseTrue : powB01 ⟨false, Mark.pure⟩ ⟨true, Mark.pure⟩ = ⟨false, Mark.pure⟩ := rfl
theorem exTrueFalse : powB01 ⟨true, Mark.pure⟩ ⟨false, Mark.pure⟩ = ⟨true, Mark.pure⟩ := rfl
theorem exFalseFalse : powB01 ⟨false, Mark.pure⟩ ⟨false, Mark.pure⟩ = ⟨true, Mark.pure⟩ := rfl
theorem exTrueTrue : powB01 ⟨true, Mark.pure⟩ ⟨true, Mark.pure⟩ = ⟨true, Mark.pure⟩ := rfl
theorem distSameValDiffMark : distB ⟨true, Mark.pos⟩ ⟨true, Mark.neg⟩ = 1 := rfl
theorem distDiffVal : distB ⟨true, Mark.pos⟩ ⟨false, Mark.pos⟩ = 2 := rfl

-- corrigido: `use` e tatica da Mathlib e nao existe sem import
theorem altSeqWeak : TendsWeak altSeq ⟨true, Mark.pure⟩ :=
  ⟨0, fun n _ => by unfold altSeq; split <;> rfl⟩

-- faltava: a parte "nao estabiliza forte" (vale para qualquer limite)
theorem altSeqNotStrong (lim : B01) : ¬ TendsStrong altSeq lim := by
  intro ⟨N, h⟩
  have h0 : altSeq (2 * N) = lim := h (2 * N) (by omega)
  have h1 : altSeq (2 * N + 1) = lim := h (2 * N + 1) (by omega)
  have e0 : altSeq (2 * N) = ⟨true, Mark.pos⟩ := by
    unfold altSeq; rw [if_pos (show 2 * N % 2 = 0 by omega)]
  have e1 : altSeq (2 * N + 1) = ⟨true, Mark.neg⟩ := by
    unfold altSeq; rw [if_neg (show ¬ (2 * N + 1) % 2 = 0 by omega)]
  rw [e0] at h0
  rw [e1] at h1
  exact absurd (h0.trans h1.symm) (by decide)

-- faltava: ligar `distB` aos dois limites
theorem distZero (a b : B01) : distB a b = 0 ↔ a = b := by
  unfold distB
  by_cases h : a = b
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    by_cases hv : a.val = b.val
    · rw [if_pos hv]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h⟩
    · rw [if_neg hv]; exact ⟨fun e => absurd e (by decide), fun e => absurd e h⟩

theorem distLeOne (a b : B01) : distB a b ≤ 1 ↔ a.val = b.val := by
  unfold distB
  by_cases h : a = b
  · rw [if_pos h]; exact ⟨fun _ => by rw [h], fun _ => by decide⟩
  · rw [if_neg h]
    by_cases hv : a.val = b.val
    · rw [if_pos hv]; exact ⟨fun _ => hv, fun _ => by decide⟩
    · rw [if_neg hv]; exact ⟨fun e => absurd e (by decide), fun e => absurd e hv⟩

theorem strongImpliesWeak (s : Nat → B01) (l : B01) (h : TendsStrong s l) : TendsWeak s l :=
  match h with
  | ⟨N, hN⟩ => ⟨N, fun n hn => by rw [hN n hn]⟩

/-! ### Ligacao com a Mathlib -/

instance : Max Mark := ⟨combine⟩

/-- `combine` e o supremo de um semirreticulado: pure < pos, neg < deg < pi. -/
instance : SemilatticeSup Mark :=
  SemilatticeSup.mk' combineComm combineAssoc combineIdem

theorem dez_elementos : Fintype.card B01 = 10 := by decide

instance : TopologicalSpace B01 := ⊥
instance : DiscreteTopology B01 := ⟨rfl⟩

/-- O limite forte e o `Tendsto` da Mathlib na topologia discreta. -/
theorem tendsStrong_iff (s : ℕ → B01) (l : B01) : TendsStrong s l ↔ Tendsto s atTop (𝓝 l) := by
  rw [nhds_discrete, tendsto_pure, eventually_atTop]
  exact Iff.rfl

/-- O limite fraco e o `Tendsto` dos valores booleanos. -/
theorem tendsWeak_iff (s : ℕ → B01) (l : B01) :
    TendsWeak s l ↔ Tendsto (fun n => (s n).val) atTop (𝓝 l.val) := by
  rw [nhds_discrete, tendsto_pure, eventually_atTop]
  exact Iff.rfl

theorem distB_ultra (a b c : B01) : distB a c ≤ max (distB a b) (distB b c) := by
  by_cases hac : a = c
  · simp [distB, hac]
  by_cases hab : a = b
  · subst hab; exact le_max_right _ _
  by_cases hbc : b = c
  · subst hbc; exact le_max_left _ _
  unfold distB
  rw [if_neg hac, if_neg hab, if_neg hbc]
  by_cases h1 : a.val = b.val <;> by_cases h2 : b.val = c.val
  · rw [if_pos (h1.trans h2), if_pos h1, if_pos h2]; decide
  · rw [if_neg (fun h => h2 (h1.symm.trans h)), if_pos h1, if_neg h2]; decide
  · rw [if_neg (fun h => h1 (h.trans h2.symm)), if_neg h1, if_pos h2]; decide
  · rw [if_neg h1, if_neg h2]; split <;> decide

/-! ## B02: o significado das marcas como modos de aproximacao de zero -/

/-- `pure` = nenhum modo; `pi` = qualquer comportamento. -/
def classe : Mark → Filter ℝ
  | .pure => ⊥
  | .pos => 𝓝[>] 0
  | .neg => 𝓝[<] 0
  | .deg => 𝓝[≠] 0
  | .pi => ⊤

theorem mais_le_furado : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ h => ne_of_gt h
theorem menos_le_furado : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ h => ne_of_lt h

/-- **`combine` e a uniao dos modos** (uma sequencia que usa um ou outro), nas cinco marcas. -/
theorem classe_combine (a b : Mark) : classe (combine a b) = classe a ⊔ classe b := by
  cases a <;> cases b <;>
    first
    | exact (sup_of_le_right bot_le).symm
    | exact (sup_of_le_left bot_le).symm
    | exact (sup_of_le_left le_top).symm
    | exact (sup_of_le_right le_top).symm
    | exact (sup_of_le_left le_rfl).symm
    | exact (sup_of_le_left mais_le_furado).symm
    | exact (sup_of_le_right mais_le_furado).symm
    | exact (sup_of_le_left menos_le_furado).symm
    | exact (sup_of_le_right menos_le_furado).symm
    | exact BibliotecaNulos.furado_eq
    | (rw [sup_comm]; exact BibliotecaNulos.furado_eq)

/-- Produto: regra dos sinais; `pure` (vazio) absorve tudo. -/
def prodMarca (a b : Mark) : Mark :=
  if a = .pure ∨ b = .pure then .pure
  else if a = .pi ∨ b = .pi then .pi
  else if a = .deg ∨ b = .deg then .deg
  else if a = b then .pos else .neg

theorem prodMarca_comm (a b : Mark) : prodMarca a b = prodMarca b a := by
  cases a <;> cases b <;> rfl
theorem prodMarca_assoc (a b c : Mark) :
    prodMarca (prodMarca a b) c = prodMarca a (prodMarca b c) := by
  cases a <;> cases b <;> cases c <;> rfl

section Produtos
variable {α : Type*} {l : Filter α} {f g : α → ℝ}

theorem prod_pos_pos (hf : Tendsto f l (𝓝[>] 0)) (hg : Tendsto g l (𝓝[>] 0)) :
    Tendsto (fun x => f x * g x) l (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg ⊢
  refine ⟨by simpa using hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h1 h2
  exact mul_pos h1 h2

theorem prod_pos_neg (hf : Tendsto f l (𝓝[>] 0)) (hg : Tendsto g l (𝓝[<] 0)) :
    Tendsto (fun x => f x * g x) l (𝓝[<] 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg ⊢
  refine ⟨by simpa using hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h1 h2
  exact mul_neg_of_pos_of_neg h1 h2

theorem prod_neg_pos (hf : Tendsto f l (𝓝[<] 0)) (hg : Tendsto g l (𝓝[>] 0)) :
    Tendsto (fun x => f x * g x) l (𝓝[<] 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg ⊢
  refine ⟨by simpa using hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h1 h2
  exact mul_neg_of_neg_of_pos h1 h2

theorem prod_neg_neg (hf : Tendsto f l (𝓝[<] 0)) (hg : Tendsto g l (𝓝[<] 0)) :
    Tendsto (fun x => f x * g x) l (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg ⊢
  refine ⟨by simpa using hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h1 h2
  exact mul_pos_of_neg_of_neg h1 h2

theorem prod_furado (hf : Tendsto f l (𝓝[≠] 0)) (hg : Tendsto g l (𝓝[≠] 0)) :
    Tendsto (fun x => f x * g x) l (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg ⊢
  refine ⟨by simpa using hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h1 h2
  exact mul_ne_zero h1 h2

/-- A soma de `NULL^+` com `NULL^-` so garante tender a zero. -/
theorem soma_pos_neg (hf : Tendsto f l (𝓝[>] 0)) (hg : Tendsto g l (𝓝[<] 0)) :
    Tendsto (fun x => f x + g x) l (𝓝 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg
  simpa using hf.1.add hg.1

theorem soma_pos_pos (hf : Tendsto f l (𝓝[>] 0)) (hg : Tendsto g l (𝓝[>] 0)) :
    Tendsto (fun x => f x + g x) l (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff] at hf hg ⊢
  refine ⟨by simpa using hf.1.add hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x h1 h2
  exact add_pos h1 h2

end Produtos

/-- **A tabela de produto e correta** nas 25 combinacoes de marcas. -/
theorem produto_correto (a b : Mark) :
    Tendsto (fun p : ℝ × ℝ => p.1 * p.2) (classe a ×ˢ classe b) (classe (prodMarca a b)) := by
  cases a <;> cases b <;>
    first
    | (simp only [classe, Filter.bot_prod, Filter.prod_bot]; exact tendsto_bot)
    | exact tendsto_top
    | exact prod_pos_pos tendsto_fst tendsto_snd
    | exact prod_pos_neg tendsto_fst tendsto_snd
    | exact prod_neg_pos tendsto_fst tendsto_snd
    | exact prod_neg_neg tendsto_fst tendsto_snd
    | exact prod_furado tendsto_fst tendsto_snd
    | exact prod_furado tendsto_fst (tendsto_snd.mono_right mais_le_furado)
    | exact prod_furado tendsto_fst (tendsto_snd.mono_right menos_le_furado)
    | exact prod_furado (tendsto_fst.mono_right mais_le_furado) tendsto_snd
    | exact prod_furado (tendsto_fst.mono_right menos_le_furado) tendsto_snd

/-- A soma `NULL^+ + NULL^-` pode ser exatamente zero: por isso nao cabe em `deg`. -/
theorem soma_pode_ser_zero_exato : ∀ x : ℝ, x + -x = 0 := add_neg_cancel
theorem soma_pode_ficar_positiva : ∀ x : ℝ, (x + x) + -x = x := fun x => by ring
theorem soma_pode_ficar_negativa : ∀ x : ℝ, x + (-x + -x) = -x := fun x => by ring

end ATKNulos

#print axioms ATKNulos.classe_combine
#print axioms ATKNulos.produto_correto

end

-- ================= Parte4_Modelos =================
section

namespace ATK.Conditional.Hodge

universe u v

/-- Interface: classes racionais em H^{2p}(X, ℚ), tipo (p,p), e classes algébricas. -/
structure HodgeModel where
  Variety : Type u
  SmoothProjective : Variety → Prop
  dim : Variety → ℕ
  /-- `Class X p` = H^{2p}(X, ℚ) -/
  Class : Variety → ℕ → Type v
  /-- α é de tipo (p,p) -/
  IsHodge : {X : Variety} → {p : ℕ} → Class X p → Prop
  /-- α é combinação ℚ-linear de classes de subvariedades -/
  IsAlgebraic : {X : Variety} → {p : ℕ} → Class X p → Prop

/-- Enunciado-alvo. -/
def HodgeConjecture (M : HodgeModel.{u, v}) : Prop :=
  ∀ X, M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p), M.IsHodge α → M.IsAlgebraic α

/-- PONTE: casos conhecidos (p ≤ 1 ou p ≥ dim X − 1). -/
def KnownCases (M : HodgeModel.{u, v}) : Prop :=
  ∀ X, M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p),
    (p ≤ 1 ∨ M.dim X ≤ p + 1) → M.IsHodge α → M.IsAlgebraic α

/-- HIPÓTESE ABERTA: codimensões do meio, 2 ≤ p ≤ dim X − 2. -/
def MiddleCodimension (M : HodgeModel.{u, v}) : Prop :=
  ∀ X, M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p),
    2 ≤ p → p + 2 ≤ M.dim X → M.IsHodge α → M.IsAlgebraic α

end ATK.Conditional.Hodge

namespace ATK.Conditional.BSD

universe u

/-- Interface: curvas elípticas sobre ℚ com posto algébrico e analítico. -/
structure BSDModel where
  Curve : Type u
  /-- posto de Mordell–Weil de E(ℚ) -/
  rank : Curve → ℕ
  /-- ord_{s=1} L(E, s) -/
  analyticRank : Curve → ℕ
  /-- Ш(E) finito e L^{(r)}(E,1)/r! = Ω · Reg · ∏ c_p · #Ш / #tors² -/
  RefinedFormula : Curve → Prop

/-- Parte de posto do enunciado. -/
def BSDRank (M : BSDModel.{u}) : Prop :=
  ∀ E, M.analyticRank E = M.rank E

/-- Enunciado-alvo completo (posto + fórmula refinada). -/
def BSDFull (M : BSDModel.{u}) : Prop :=
  BSDRank M ∧ ∀ E, M.RefinedFormula E

/-- PONTE: Gross–Zagier–Kolyvagin. -/
def GrossZagierKolyvagin (M : BSDModel.{u}) : Prop :=
  ∀ E, M.analyticRank E ≤ 1 → M.rank E = M.analyticRank E

/-- HIPÓTESE ABERTA: posto analítico ≥ 2. -/
def RankOpen (M : BSDModel.{u}) : Prop :=
  ∀ E, 2 ≤ M.analyticRank E → M.rank E = M.analyticRank E

/-- HIPÓTESE ABERTA: fórmula refinada. -/
def RefinedOpen (M : BSDModel.{u}) : Prop :=
  ∀ E, M.RefinedFormula E

end ATK.Conditional.BSD

namespace ATK.Conditional.YangMills

universe u v w

/-- Interface do problema. -/
structure YMModel where
  Group : Type u
  CompactSimple : Group → Prop
  /-- candidatos a medida euclidiana em ℝ⁴ -/
  Euclidean : Type v
  /-- axiomas OS + é o limite contínuo de Yang–Mills com grupo G -/
  OSAxioms : Group → Euclidean → Prop
  /-- correlações decaem como e^{-m|x|} -/
  ClusterRate : Euclidean → ℝ → Prop
  /-- teorias quânticas (Wightman) em ℝ⁴ -/
  Quantum : Type w
  reconstruct : Euclidean → Quantum
  IsQuantumYM : Group → Quantum → Prop
  /-- espectro do Hamiltoniano ⊆ {0} ∪ [Δ, ∞) -/
  GapAtLeast : Quantum → ℝ → Prop

/-- Enunciado-alvo (Clay). -/
def ClayYM (M : YMModel.{u, v, w}) : Prop :=
  ∀ G, M.CompactSimple G → ∃ T, M.IsQuantumYM G T ∧ ∃ Δ : ℝ, 0 < Δ ∧ M.GapAtLeast T Δ

/-- PONTE: reconstrução de Osterwalder–Schrader. -/
def OSReconstruction (M : YMModel.{u, v, w}) : Prop :=
  ∀ G μ, M.OSAxioms G μ →
    M.IsQuantumYM G (M.reconstruct μ) ∧ ∀ m, M.ClusterRate μ m → M.GapAtLeast (M.reconstruct μ) m

/-- HIPÓTESE ABERTA: construção 4D com clustering exponencial. -/
def ConstructiveYM4D (M : YMModel.{u, v, w}) : Prop :=
  ∀ G, M.CompactSimple G → ∃ μ, M.OSAxioms G μ ∧ ∃ m : ℝ, 0 < m ∧ M.ClusterRate μ m

end ATK.Conditional.YangMills

end

-- ================= Parte5_Dependencia =================
section

/-
  SPDX-License-Identifier: CC0-1.0
  NAO COMPILADO.

  Completa `ATK.FinalRoot.ns_depende_do_modelo` e `pnp_depende_do_modelo` para as tres
  linhas restantes: em Hodge, BSD e Yang-Mills o enunciado parametrico e verdadeiro num
  modelo e falso noutro. Logo as ligacoes L3, L4 e L5 sao obrigatorias.
  Classificacao: ferramenta. Nao prova nenhum dos problemas.
-/

namespace ObrigacoesParametros

open ATK.Conditional

theorem hodge_depende_do_modelo :
    (∃ M : Hodge.HodgeModel.{0, 0}, Hodge.HodgeConjecture M) ∧
      (∃ M : Hodge.HodgeModel.{0, 0}, ¬ Hodge.HodgeConjecture M) := by
  constructor
  · refine ⟨{ Variety := Unit, SmoothProjective := fun _ => True, dim := fun _ => 0,
              Class := fun _ _ => Unit, IsHodge := fun _ => True,
              IsAlgebraic := fun _ => True }, ?_⟩
    intro _ _ _ _ _
    trivial
  · refine ⟨{ Variety := Unit, SmoothProjective := fun _ => True, dim := fun _ => 0,
              Class := fun _ _ => Unit, IsHodge := fun _ => True,
              IsAlgebraic := fun _ => False }, ?_⟩
    intro h
    exact h () trivial 0 () trivial

theorem bsd_depende_do_modelo :
    (∃ M : BSD.BSDModel.{0}, BSD.BSDFull M) ∧ (∃ M : BSD.BSDModel.{0}, ¬ BSD.BSDFull M) := by
  constructor
  · refine ⟨{ Curve := Unit, rank := fun _ => 0, analyticRank := fun _ => 0,
              RefinedFormula := fun _ => True }, ?_⟩
    exact ⟨fun _ => rfl, fun _ => trivial⟩
  · refine ⟨{ Curve := Unit, rank := fun _ => 0, analyticRank := fun _ => 0,
              RefinedFormula := fun _ => False }, ?_⟩
    intro h
    exact h.2 ()

theorem ym_depende_do_modelo :
    (∃ M : YangMills.YMModel.{0, 0, 0}, YangMills.ClayYM M) ∧
      (∃ M : YangMills.YMModel.{0, 0, 0}, ¬ YangMills.ClayYM M) := by
  constructor
  · refine ⟨{ Group := Unit, CompactSimple := fun _ => True, Euclidean := Unit,
              OSAxioms := fun _ _ => True, ClusterRate := fun _ _ => True, Quantum := Unit,
              reconstruct := fun _ => (), IsQuantumYM := fun _ _ => True,
              GapAtLeast := fun _ _ => True }, ?_⟩
    intro _ _
    exact ⟨(), trivial, 1, one_pos, trivial⟩
  · refine ⟨{ Group := Unit, CompactSimple := fun _ => True, Euclidean := Unit,
              OSAxioms := fun _ _ => True, ClusterRate := fun _ _ => True, Quantum := Unit,
              reconstruct := fun _ => (), IsQuantumYM := fun _ _ => False,
              GapAtLeast := fun _ _ => True }, ?_⟩
    intro h
    obtain ⟨_, hQ, _⟩ := h () trivial
    exact hQ

end ObrigacoesParametros

#print axioms ObrigacoesParametros.hodge_depende_do_modelo
#print axioms ObrigacoesParametros.bsd_depende_do_modelo
#print axioms ObrigacoesParametros.ym_depende_do_modelo

end
