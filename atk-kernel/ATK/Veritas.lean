/-
  ShantiDraconis · Veritas
  Valores-verdade vetoriais: nada é só verdadeiro, nada é só falso.

  Base na literatura (não é resultado novo):
  • Belnap–Dunn: lógica de 4 valores (V, F, Ambos, Nada)
  • Ginsberg: bireticulados (ordem de verdade ≤t, ordem de conhecimento ≤k)
  • da Costa–Abe, LPA2v: anotação (μ, λ), certeza μ − λ, contradição μ + λ − 1

  Só Lean 4 core: sem Mathlib, sem sorry, sem `axiom` próprio.
  A lógica do kernel (Prop) continua clássica. A lógica vetorial é um
  OBJETO dentro do Lean, e todos os teoremas sobre ela são provados no kernel.
-/

namespace ShantiDraconis.Veritas

/-! ## 0. Graus de evidência -/

/-- Grau de evidência discretizado: 0, ½, 1. -/
inductive Grau where
  | zero
  | meio
  | um
  deriving DecidableEq, Repr

namespace Grau

/-- Escala inteira 0, 1, 2 (= 2 × grau). -/
def toNat : Grau → Nat
  | zero => 0
  | meio => 1
  | um   => 2

/-- Escala percentual 0, 50, 100. -/
def pct : Grau → Nat
  | zero => 0
  | meio => 50
  | um   => 100

theorem pct_le (g : Grau) : g.pct ≤ 100 := by
  cases g <;> decide

def menor : Grau → Grau → Grau
  | zero, _    => zero
  | meio, zero => zero
  | meio, _    => meio
  | um,   b    => b

def maior : Grau → Grau → Grau
  | zero, b    => b
  | meio, um   => um
  | meio, _    => meio
  | um,   _    => um

def leq (a b : Grau) : Bool := Nat.ble a.toNat b.toNat

end Grau

/-! ## 1. Vetor de evidência (μ, λ) -/

/-- Valor-verdade vetorial: grau a favor (μ) e grau contra (λ). -/
structure Ev where
  pro    : Grau
  contra : Grau
  deriving DecidableEq, Repr

/-- Verdadeiro puro (1, 0). -/
def V      : Ev := ⟨.um, .zero⟩
/-- Falso puro (0, 1). -/
def F      : Ev := ⟨.zero, .um⟩
/-- Coexistente: verdadeiro e falso ao mesmo tempo (1, 1). -/
def Ambos  : Ev := ⟨.um, .um⟩
/-- Nada: nem verdadeiro nem falso (0, 0). -/
def Nada   : Ev := ⟨.zero, .zero⟩
/-- Indeterminado central (½, ½). -/
def I      : Ev := ⟨.meio, .meio⟩
/-- Verdadeiro com contra parcial (1, ½). -/
def Vmeio  : Ev := ⟨.um, .meio⟩
/-- Verdadeiro fraco (½, 0). -/
def Vfraco : Ev := ⟨.meio, .zero⟩

/-- Classe pelo sinal da certeza. Cada classe tem vários pontos exatos. -/
inductive Classe where
  | verdadeiro
  | falso
  | indeterminado
  deriving DecidableEq, Repr

namespace Ev

/-- Negação: troca pró e contra. -/
def neg (x : Ev) : Ev := ⟨x.contra, x.pro⟩
/-- Conjunção (ínfimo em ≤t). -/
def e (x y : Ev) : Ev := ⟨Grau.menor x.pro y.pro, Grau.maior x.contra y.contra⟩
/-- Disjunção (supremo em ≤t). -/
def ou (x y : Ev) : Ev := ⟨Grau.maior x.pro y.pro, Grau.menor x.contra y.contra⟩
/-- Consenso ⊗ (ínfimo em ≤k). -/
def consenso (x y : Ev) : Ev := ⟨Grau.menor x.pro y.pro, Grau.menor x.contra y.contra⟩
/-- Acúmulo ⊕ (supremo em ≤k). -/
def acumulo (x y : Ev) : Ev := ⟨Grau.maior x.pro y.pro, Grau.maior x.contra y.contra⟩
/-- Ordem de verdade ≤t. -/
def leT (x y : Ev) : Bool := Grau.leq x.pro y.pro && Grau.leq y.contra x.contra
/-- Ordem de conhecimento ≤k. -/
def leK (x y : Ev) : Bool := Grau.leq x.pro y.pro && Grau.leq x.contra y.contra
/-- Valor designado (Belnap): evidência a favor máxima. -/
def designado : Ev → Bool
  | ⟨.um, _⟩ => true
  | _        => false
/-- Certeza × 2 = 2(μ − λ) ∈ [−2, 2]. -/
def certeza (x : Ev) : Int := (x.pro.toNat : Int) - (x.contra.toNat : Int)
/-- Contradição × 2 = 2(μ + λ − 1) ∈ [−2, 2]. -/
def contradicao (x : Ev) : Int := (x.pro.toNat : Int) + (x.contra.toNat : Int) - 2

def classe (x : Ev) : Classe :=
  if x.contra.toNat < x.pro.toNat then Classe.verdadeiro
  else if x.pro.toNat < x.contra.toNat then Classe.falso
  else Classe.indeterminado

/-- O booleano entra como caso particular. -/
def ofBool : Bool → Ev
  | true  => V
  | false => F

/-- Booleano só como consequência final: existe apenas nos vetores puros. -/
def final : Ev → Option Bool
  | ⟨.um, .zero⟩ => some true
  | ⟨.zero, .um⟩ => some false
  | _            => none

/-- Os 9 vetores discretos. -/
def todos : List Ev :=
  [⟨.zero, .zero⟩, ⟨.zero, .meio⟩, ⟨.zero, .um⟩,
   ⟨.meio, .zero⟩, ⟨.meio, .meio⟩, ⟨.meio, .um⟩,
   ⟨.um,   .zero⟩, ⟨.um,   .meio⟩, ⟨.um,   .um⟩]

end Ev

open Ev

/-! ## 2. Álgebra: bireticulado de De Morgan -/

theorem neg_neg (x : Ev) : neg (neg x) = x := by
  cases x; rfl

theorem deMorgan_e (x y : Ev) : neg (e x y) = ou (neg x) (neg y) := rfl

theorem deMorgan_ou (x y : Ev) : neg (ou x y) = e (neg x) (neg y) := rfl

/-- A negação preserva o conhecimento (comuta com ⊗). -/
theorem neg_consenso (x y : Ev) : neg (consenso x y) = consenso (neg x) (neg y) := rfl

theorem e_comm : ∀ x y : Ev, e x y = e y x
  | ⟨a, b⟩, ⟨c, d⟩ => by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem e_assoc : ∀ x y z : Ev, e (e x y) z = e x (e y z)
  | ⟨a, b⟩, ⟨c, d⟩, ⟨g, h⟩ => by
    cases a <;> cases b <;> cases c <;> cases d <;> cases g <;> cases h <;> rfl

theorem absorcao : ∀ x y : Ev, e x (ou x y) = x
  | ⟨a, b⟩, ⟨c, d⟩ => by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Entrelaçamento: ∧ é monótono na ordem de conhecimento. -/
theorem e_mono_K : ∀ x y z : Ev, leK x y = true → leK (e x z) (e y z) = true
  | ⟨a, b⟩, ⟨c, d⟩, ⟨g, h⟩ => by
    cases a <;> cases b <;> cases c <;> cases d <;> cases g <;> cases h <;> decide

/-- A negação inverte a ordem de verdade. -/
theorem neg_antitona_T : ∀ x y : Ev, leT x y = true → leT (neg y) (neg x) = true
  | ⟨a, b⟩, ⟨c, d⟩ => by
    cases a <;> cases b <;> cases c <;> cases d <;> decide

/-! ## 3. Coexistência sem explosão; lacuna sem terceiro excluído -/

/-- Paraconsistente: p ∧ ¬p designado NÃO implica tudo. -/
theorem nao_explode :
    ¬ ∀ p q : Ev, designado (e p (neg p)) = true → designado q = true := by
  intro h
  exact absurd (h Ambos F rfl) (by decide)

/-- Paracompleto: p ∨ ¬p pode não ser designado. -/
theorem sem_terceiro_excluido :
    designado (ou Nada (neg Nada)) = false ∧ designado (ou I (neg I)) = false :=
  ⟨rfl, rfl⟩

/-! ## 4. O booleano é caso particular, e o vetor diz mais -/

theorem ofBool_e (a b : Bool) : ofBool (a && b) = e (ofBool a) (ofBool b) := by
  cases a <;> cases b <;> rfl

theorem ofBool_ou (a b : Bool) : ofBool (a || b) = ou (ofBool a) (ofBool b) := by
  cases a <;> cases b <;> rfl

theorem ofBool_not (a : Bool) : ofBool (!a) = neg (ofBool a) := by
  cases a <;> rfl

theorem final_ofBool (b : Bool) : final (ofBool b) = some b := by
  cases b <;> rfl

/-- Só os vetores puros colapsam em booleano. -/
theorem final_some : ∀ (x : Ev) (b : Bool), final x = some b → x = ofBool b
  | ⟨a, c⟩, b => by
    cases a <;> cases c <;> cases b <;> decide

/-- Nenhuma função Bool → Bool calcula designado(¬x) a partir de designado(x):
    projetar em verdadeiro/falso perde informação que o vetor carrega. -/
theorem bool_nao_basta :
    ¬ ∃ f : Bool → Bool, ∀ x : Ev, designado (neg x) = f (designado x) := by
  intro ⟨f, hf⟩
  have h1 : false = f true := hf V
  have h2 : true = f true := hf Ambos
  exact absurd (h1.trans h2.symm) (by decide)

/-! ## 5. Classes inteiras de pontos exatos -/

/-- Três indeterminados distintos: mesma certeza 0, contradições −2, 0, 2. -/
theorem indeterminados_distintos :
    classe Nada = Classe.indeterminado ∧ classe I = Classe.indeterminado ∧
    classe Ambos = Classe.indeterminado ∧
    Nada ≠ I ∧ I ≠ Ambos ∧ Nada ≠ Ambos ∧
    certeza Nada = 0 ∧ certeza I = 0 ∧ certeza Ambos = 0 ∧
    contradicao Nada = -2 ∧ contradicao I = 0 ∧ contradicao Ambos = 2 := by
  decide

/-- Três verdadeiros distintos: Vmeio e Vfraco têm a mesma certeza,
    mas contradição oposta. -/
theorem verdadeiros_distintos :
    classe V = Classe.verdadeiro ∧ classe Vmeio = Classe.verdadeiro ∧
    classe Vfraco = Classe.verdadeiro ∧
    V ≠ Vmeio ∧ V ≠ Vfraco ∧ Vmeio ≠ Vfraco ∧
    certeza V = 2 ∧ certeza Vmeio = 1 ∧ certeza Vfraco = 1 ∧
    contradicao Vmeio = 1 ∧ contradicao Vfraco = -1 := by
  decide

theorem todos_completo : ∀ x : Ev, x ∈ todos
  | ⟨a, b⟩ => by
    cases a <;> cases b <;> decide

/-- 9 pontos = 3 verdadeiros + 3 falsos + 3 indeterminados. -/
theorem tres_classes_de_tres :
    (todos.filter (fun x => classe x == Classe.verdadeiro)).length = 3 ∧
    (todos.filter (fun x => classe x == Classe.falso)).length = 3 ∧
    (todos.filter (fun x => classe x == Classe.indeterminado)).length = 3 := by
  decide

/-! ## 6. Estado percentual: verdadeiro %, falso %, coexistente (erro) %, nada % -/

/-- Vetor de evidência em pontos percentuais. -/
structure Ev100 where
  pro     : Nat
  contra  : Nat
  hpro    : pro ≤ 100
  hcontra : contra ≤ 100

namespace Ev100

/-- % coexistente = erro/contradição: parte em que pró e contra se sobrepõem. -/
def coexistente (x : Ev100) : Nat := min x.pro x.contra
/-- % verdadeiro líquido. -/
def verdadeiro (x : Ev100) : Nat := x.pro - min x.pro x.contra
/-- % falso líquido. -/
def falso (x : Ev100) : Nat := x.contra - min x.pro x.contra
/-- % nada = lacuna (falta de evidência). -/
def nada (x : Ev100) : Nat := 100 - max x.pro x.contra

/-- Relatório: (verdadeiro %, falso %, coexistente/erro %, nada %). -/
def relatorio (x : Ev100) : Nat × Nat × Nat × Nat :=
  (x.verdadeiro, x.falso, x.coexistente, x.nada)

/-- As quatro partes sempre fecham 100 %. -/
theorem soma_100 (x : Ev100) :
    x.verdadeiro + x.falso + x.coexistente + x.nada = 100 := by
  have h1 := x.hpro
  have h2 := x.hcontra
  unfold Ev100.verdadeiro Ev100.falso Ev100.coexistente Ev100.nada
  omega

/-- O relatório reconstrói o vetor: nada se perde. -/
theorem reconstroi (x : Ev100) :
    x.verdadeiro + x.coexistente = x.pro ∧ x.falso + x.coexistente = x.contra := by
  unfold Ev100.verdadeiro Ev100.falso Ev100.coexistente
  omega

/-- Verdadeiro líquido e falso líquido nunca são positivos juntos;
    a sobreposição vai inteira para "coexistente". -/
theorem v_ou_f_zero (x : Ev100) : x.verdadeiro = 0 ∨ x.falso = 0 := by
  unfold Ev100.verdadeiro Ev100.falso
  omega

end Ev100

/-- Vetor discreto → percentual. -/
def Ev.pct (x : Ev) : Ev100 := ⟨x.pro.pct, x.contra.pct, Grau.pct_le _, Grau.pct_le _⟩

example : (Ev.pct V).relatorio     = (100, 0, 0, 0) := by decide
example : (Ev.pct Ambos).relatorio = (0, 0, 100, 0) := by decide
example : (Ev.pct I).relatorio     = (0, 0, 50, 50) := by decide
example : (Ev.pct Vmeio).relatorio = (50, 0, 50, 0) := by decide

/-- 70 % de evidência a favor, 40 % contra. -/
def exemplo : Ev100 := ⟨70, 40, by decide, by decide⟩

/-- → 30 % verdadeiro, 0 % falso, 40 % coexistente (erro), 30 % nada. -/
example : exemplo.relatorio = (30, 0, 40, 30) := by decide

/-! ## 7. Zeros sem truncamento: 0/0 é o indeterminado exato I

Na convenção da Mathlib, `a / 0 = 0` para todo `a`: a divisão por zero é truncada em 0,
e o valor de `a` se perde. Aqui cada quociente por zero vira um valor exato próprio:
`0/0` é o indeterminado vetorial `I` (½, ½) e `a/0` com `a ≠ 0` é o polo que guarda `a`. -/

/-- Número estendido: valor comum, polo `a/0` (guarda `a`) ou indeterminado vetorial. -/
inductive NumI (α : Type) where
  | val   : α → NumI α
  | polo  : α → NumI α
  | indet : Ev → NumI α

namespace NumI

variable {α : Type} [DecidableEq α] [OfNat α 0] [Div α]

/-- Quociente sem truncamento. -/
def quociente (a b : α) : NumI α :=
  if b = 0 then (if a = 0 then indet I else polo a) else val (a / b)

/-- `0/0 = I`, o indeterminado exato. -/
theorem zero_div_zero : quociente (0 : α) 0 = indet I := by
  unfold quociente
  rw [if_pos rfl, if_pos rfl]

/-- `a/0 = polo a` para `a ≠ 0`. -/
theorem div_zero_polo (a : α) (ha : a ≠ 0) : quociente a 0 = polo a := by
  unfold quociente
  rw [if_pos rfl, if_neg ha]

/-- Nada se trunca: `a/0` determina `a`. (Com `a/0 = 0`, isto falha.) -/
theorem nao_trunca (a b : α) (h : quociente a 0 = quociente b 0) : a = b := by
  unfold quociente at h
  rw [if_pos rfl, if_pos rfl] at h
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · rw [ha, hb]
  · rw [if_pos ha, if_neg hb] at h
    cases h
  · rw [if_neg ha, if_pos hb] at h
    cases h
  · rw [if_neg ha, if_neg hb] at h
    exact NumI.polo.inj h

end NumI

/-- O indeterminado `I = 0/0` em percentuais: 50 % coexistente, 50 % nada. -/
example : (Ev.pct I).relatorio = (0, 0, 50, 50) := by decide

end ShantiDraconis.Veritas

#print axioms ShantiDraconis.Veritas.bool_nao_basta
#print axioms ShantiDraconis.Veritas.Ev100.soma_100
