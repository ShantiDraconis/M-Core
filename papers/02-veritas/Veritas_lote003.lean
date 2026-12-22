/-
  ShantiDraconis · Veritas (lote 003: cone de luz, atrito, gato e Bell)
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

/-- **OPEN_MATH e CLOSED_MATH convergem.** Com `OPEN = ¬CLOSED`, quando um dos dois vira booleano o outro vira
    exatamente a negação; e enquanto um não é booleano, o outro também não é (nunca "aberto e fechado" ao mesmo tempo). -/
theorem open_closed_convergem : ∀ x : Ev, final (neg x) = (final x).map (fun b => !b)
  | ⟨a, b⟩ => by
    cases a <;> cases b <;> rfl

/-- **O ponto de encontro de OPEN e CLOSED.** `x = ¬x` exatamente nos três pontos com pró = contra:
    Nada (0,0), I (½,½) e Ambos (1,1) — os indeterminados exatos. -/
theorem encontro_iff : ∀ x : Ev, neg x = x ↔ (x = Nada ∨ x = I ∨ x = Ambos)
  | ⟨a, b⟩ => by
    cases a <;> cases b <;> decide

/-- No ponto de encontro não há booleano: ali o sistema não está nem aberto nem fechado. -/
theorem encontro_sem_booleano : ∀ x : Ev, neg x = x → final x = none
  | ⟨a, b⟩ => by
    cases a <;> cases b <;> decide

/-- O fechamento (CLOSED puro) é o ponto mais distante do encontro: CLOSED = (1,0) e OPEN = (0,1). -/
theorem fechamento_longe_do_encontro : final V = some true ∧ final (neg V) = some false ∧ neg V ≠ V := by
  decide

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
  simp [quociente]

/-- `a/0 = polo a` para `a ≠ 0`. -/
theorem div_zero_polo (a : α) (ha : a ≠ 0) : quociente a 0 = polo a := by
  simp [quociente, ha]

/-- Nada se trunca: `a/0` determina `a`. (Com `a/0 = 0`, isto falha.) -/
theorem nao_trunca (a b : α) (h : quociente a 0 = quociente b 0) : a = b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · rw [ha, hb]
  · simp [quociente, ha, hb] at h
  · simp [quociente, ha, hb] at h
  · simp [quociente, ha, hb] at h
    exact h

end NumI

/-- O indeterminado `I = 0/0` em percentuais: 50 % coexistente, 50 % nada. -/
example : (Ev.pct I).relatorio = (0, 0, 50, 50) := by decide

/-! ## 8. Proposta R111: "fecha onde nada e tudo coexistem" -/

/-- R111: o estado em que nada e tudo coexistem é `I = 0/0`, ponto de encontro de OPEN e CLOSED
    (`neg I = I`), com relatório 50 % nada e 50 % coexistente. -/
theorem R111_nada_e_tudo_em_I : neg I = I ∧ (Ev.pct I).relatorio = (0, 0, 50, 50) := by
  decide

/-- R111, forma 1 (OPEN = ¬CLOSED): no estado onde nada e tudo coexistem não há booleano, logo não há
    FINAL_PASS por esse caminho. A tese, nesta formalização, é refutada. -/
theorem R111_forma1_refutada : ¬ (final I = some true) := by
  decide

/-! ## 9. O eixo da coexistência: pró = contra -/

/-- O eixo onde verdadeiro e falso pesam igual: Nada (0,0), I (½,½), Ambos (1,1). -/
def eixo (x : Ev) : Bool := x.pro == x.contra

theorem eixo_iff : ∀ x : Ev, eixo x = true ↔ (x = Nada ∨ x = I ∨ x = Ambos)
  | ⟨a, b⟩ => by
    cases a <;> cases b <;> decide

/-- A negação não sai do eixo (no eixo, ¬x = x). -/
theorem eixo_fechado_neg : ∀ x : Ev, eixo x = true → eixo (neg x) = true
  | ⟨a, b⟩ => by
    cases a <;> cases b <;> decide

/-- Os operadores de conhecimento (⊗ consenso, ⊕ acúmulo) não saem do eixo: são as leis internas dele. -/
theorem eixo_fechado_conhecimento : ∀ x y : Ev, eixo x = true → eixo y = true →
    eixo (consenso x y) = true ∧ eixo (acumulo x y) = true
  | ⟨a, b⟩, ⟨c, d⟩ => by
    cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- No eixo, só o conhecimento cresce: Nada ≤k I ≤k Ambos. -/
theorem eixo_cadeia : leK Nada I = true ∧ leK I Ambos = true := by
  decide

/-- Do nada e do tudo nascem o verdadeiro e o falso: Nada ∨ Ambos = V e Nada ∧ Ambos = F (fato de Belnap). -/
theorem nascem_V_e_F : ou Nada Ambos = V ∧ e Nada Ambos = F := by
  decide

/-- E ∧/∨ tiram do eixo: o verdadeiro e o falso puros não estão nele. -/
theorem V_F_fora_do_eixo : eixo V = false ∧ eixo F = false := by
  decide

/-! ## 10. Divisão total sem truncamento: ∞ ≠ 0 e 0·∞ = I (como nos *wheels* de Carlström e nos transreais) -/

namespace NumI

variable {α : Type} [DecidableEq α] [OfNat α 0] [OfNat α 1] [Mul α]

/-- O infinito: o polo de 1/0. -/
def infinito : NumI α := polo 1

/-- Produto estendido: zero vezes polo é o indeterminado exato I; o resto segue a regra natural. -/
def mul : NumI α → NumI α → NumI α
  | val a,   val b   => val (a * b)
  | val a,   polo b  => if a = 0 then indet I else polo (a * b)
  | polo a,  val b   => if b = 0 then indet I else polo (a * b)
  | polo a,  polo b  => polo (a * b)
  | indet x, _       => indet x
  | _,       indet y => indet y

/-- **0 · ∞ = I**: o encontro de zero e infinito é o indeterminado exato (50 % nada, 50 % coexistente). -/
theorem zero_vezes_infinito : mul (val (0 : α)) infinito = indet I := by
  simp [mul, infinito]

omit [DecidableEq α] [Mul α] in
/-- **∞ ≠ 0**: zero e infinito continuam distintos; não há truncamento. -/
theorem infinito_ne_zero : (infinito : NumI α) ≠ val 0 := by
  simp [infinito]

end NumI

/-! ## 11. Qubit: os estados com pró + contra = 1 são exatamente V, F e I -/

/-- Com pró = |α|² e contra = |β|² (soma 1), só V (|0⟩), F (|1⟩) e I ((|0⟩+|1⟩)/√2) cabem na escala; nenhum
    estado quântico é Ambos ("verdadeiro e falso") nem Nada. Escala inteira: pró + contra = 2. -/
theorem qubit_V_F_I : ∀ x : Ev, x.pro.toNat + x.contra.toNat = 2 ↔ (x = V ∨ x = F ∨ x = I)
  | ⟨a, b⟩ => by
    cases a <;> cases b <;> decide

/-! ## 12. Euler e os imaginários: o vetor como número complexo z = pró + i·contra

A negação da lógica é exatamente z ↦ i·z̄ (conjugar e multiplicar por i): a reflexão na reta re = im.
Os pontos fixos dessa reflexão são o eixo da coexistência. Inteiros de Gauss, sem Mathlib. -/

structure ZI where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace ZI
def mul (z w : ZI) : ZI := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : ZI) : ZI := ⟨z.re, -z.im⟩
/-- A unidade imaginária. -/
def i : ZI := ⟨0, 1⟩

/-- i² = −1. -/
theorem i_quadrado : mul i i = ⟨-1, 0⟩ := by decide

/-- **Wick (a passagem para o tempo imaginário usada por Hawking e Hartle):** com t = −i·τ, vale −t² = τ².
    A assinatura de Minkowski (−t² + x²) vira a euclidiana (τ² + x²). Só a identidade algébrica; a física fica fora. -/
theorem wick (τ : Int) : -(mul (mul ⟨0, -1⟩ ⟨τ, 0⟩) (mul ⟨0, -1⟩ ⟨τ, 0⟩)).re = τ * τ := by
  simp [mul, Int.neg_mul_neg]
end ZI

/-- O vetor (pró, contra) como inteiro de Gauss pró + i·contra (escala 0, 1, 2). -/
def Ev.toZI (x : Ev) : ZI := ⟨x.pro.toNat, x.contra.toNat⟩

/-- **A negação é z ↦ i·z̄.** -/
theorem neg_e_i_vezes_conjugado : ∀ x : Ev, (neg x).toZI = ZI.mul ZI.i (ZI.conj x.toZI)
  | ⟨a, b⟩ => by
    cases a <;> cases b <;> decide

/-- **O eixo da coexistência é a reta re = im** (parte real igual à imaginária). -/
theorem eixo_e_reta_re_im : ∀ x : Ev, eixo x = true ↔ x.toZI.re = x.toZI.im
  | ⟨a, b⟩ => by
    cases a <;> cases b <;> decide

/-! ## 13. O eixo é o cone de luz

Com x = pró (posição) e c·t = contra (tempo), o intervalo de Minkowski é s² = contra² − pró².
A negação troca tempo e espaço (s² ↦ −s²); o eixo pró = contra é o cone de luz s² = 0, onde o tempo
próprio é zero. Identificação geométrica exata; não é afirmação física nova. -/

/-- s² = (c·t)² − x², com x = pró e c·t = contra. -/
def intervaloM (p c : Int) : Int := c * c - p * p

/-- A troca pró ↔ contra (a negação) inverte o sinal do intervalo: tempo vira espaço. -/
theorem troca_inverte_intervalo (p c : Int) : intervaloM c p = - intervaloM p c := by
  simp only [intervaloM]; omega

/-- **Cone de luz geral:** para p, c ≥ 0, s² = 0 se e só se p = c (o eixo da coexistência). -/
theorem cone_de_luz_iff (p c : Nat) : intervaloM p c = 0 ↔ p = c := by
  simp only [intervaloM]
  constructor
  · intro h
    have h2 : ((c * c : Nat) : Int) = ((p * p : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul]; omega
    have h3 : c * c = p * p := Int.ofNat.inj h2
    exact (Nat.mul_self_inj.mp h3).symm
  · intro h; subst h; omega

def Ev.intervalo (x : Ev) : Int := intervaloM x.pro.toNat x.contra.toNat

/-- Para os vetores: ¬ inverte o intervalo. -/
theorem neg_inverte_intervalo : ∀ x : Ev, (neg x).intervalo = - x.intervalo
  | ⟨a, b⟩ => by cases a <;> cases b <;> decide

/-- **O eixo da coexistência é o cone de luz.** -/
theorem eixo_e_cone_de_luz : ∀ x : Ev, eixo x = true ↔ x.intervalo = 0
  | ⟨a, b⟩ => by cases a <;> cases b <;> decide

/-- V fica do lado tipo-espaço (s² < 0) e F do lado tipo-tempo (s² > 0); Nada, I e Ambos no cone. -/
theorem lados_do_cone : V.intervalo < 0 ∧ 0 < F.intervalo ∧
    Nada.intervalo = 0 ∧ I.intervalo = 0 ∧ Ambos.intervalo = 0 := by decide

/-! ## 14. Atrito: cada estado é puxado para a própria negação

Campo F(x) = ¬x − x = (c − p, p − c). Fluxo ẋ = F(x): a soma pró + contra se conserva, a tensão
pró − contra tem derivada −2·(pró − contra) (decai como e^(−2t); solução explícita na parte Mathlib),
e os pontos parados são exatamente o eixo. -/

def atrito (p c : Int) : Int × Int := (c - p, p - c)

/-- A soma pró + contra não muda (o campo não tem componente na direção da soma). -/
theorem atrito_conserva_soma (p c : Int) : (atrito p c).1 + (atrito p c).2 = 0 := by
  simp only [atrito]; omega

/-- A tensão pró − contra é puxada com taxa −2: d' = −2d. -/
theorem atrito_tensao (p c : Int) : (atrito p c).1 - (atrito p c).2 = -2 * (p - c) := by
  simp only [atrito]; omega

/-- **Os pontos parados do atrito são exatamente o eixo.** -/
theorem atrito_parado_iff (p c : Int) : atrito p c = (0, 0) ↔ p = c := by
  simp only [atrito, Prod.mk.injEq]; omega

/-- Meio passo de atrito (x + ½·F(x), escala ×2) cai no eixo de uma vez: ((p+c)/2, (p+c)/2). -/
theorem meio_passo_no_eixo (p c : Int) :
    (2 * p + (atrito p c).1, 2 * c + (atrito p c).2) = (p + c, p + c) := by
  simp only [atrito, Prod.mk.injEq]; constructor <;> omega

def Ev.soma (x : Ev) : Nat := x.pro.toNat + x.contra.toNat

/-- **Destino no eixo pela soma:** 0 → Nada, 2 → I, 4 → Ambos (soma ímpar não tem ponto do eixo na escala). -/
theorem eixo_por_soma : ∀ x : Ev, eixo x = true →
    (x.soma = 0 ∧ x = Nada) ∨ (x.soma = 2 ∧ x = I) ∨ (x.soma = 4 ∧ x = Ambos)
  | ⟨a, b⟩ => by cases a <;> cases b <;> decide

/-- **A linha dos qubits (soma 2) cruza o eixo só no I.** -/
theorem qubit_no_eixo_e_I : ∀ x : Ev, x.soma = 2 → eixo x = true → x = I
  | ⟨a, b⟩ => by cases a <;> cases b <;> decide

/-! ## 15. O gato de Schrödinger e o estado de Bell

Probabilidades na escala de meios (total 2). O gato (|vivo⟩ + |morto⟩)/√2 tem (1, 1); o estado de Bell
(|00⟩ + |11⟩)/√2 tem p00 = p11 = 1, p01 = p10 = 0. Cada parte de Bell, olhada sozinha, tem marginal (1, 1).
(A matriz densidade reduzida ½·𝟙 está na parte Mathlib.) -/

/-- Vetor a partir de pesos na escala 0, 1, 2. -/
def deEscala : Nat → Grau
  | 0 => .zero
  | 1 => .meio
  | _ => .um

def qubitEv (pVivo pMorto : Nat) : Ev := ⟨deEscala pVivo, deEscala pMorto⟩

/-- **O gato meio vivo, meio morto é o I.** -/
theorem gato_e_I : qubitEv 1 1 = I := by decide

/-- **O gato não é Ambos** (ao medir, sai um resultado só). -/
theorem gato_nao_e_Ambos : qubitEv 1 1 ≠ Ambos := by decide

structure Dois where
  p00 : Nat
  p01 : Nat
  p10 : Nat
  p11 : Nat

def Dois.parteA (d : Dois) : Ev := qubitEv (d.p00 + d.p01) (d.p10 + d.p11)
def Dois.parteB (d : Dois) : Ev := qubitEv (d.p00 + d.p10) (d.p01 + d.p11)
def bell : Dois := ⟨1, 0, 0, 1⟩

/-- **Emaranhamento:** cada parte do estado de Bell, sozinha, está no I. -/
theorem bell_partes_em_I : bell.parteA = I ∧ bell.parteB = I := by decide

/-- O todo de Bell é definido (só 00 ou 11), mas as partes são indeterminadas: a informação está na correlação. -/
theorem bell_correlacao : bell.p01 + bell.p10 = 0 ∧ bell.p00 + bell.p11 = 2 := by decide

end ShantiDraconis.Veritas

#print axioms ShantiDraconis.Veritas.nascem_V_e_F
#print axioms ShantiDraconis.Veritas.NumI.zero_vezes_infinito
#print axioms ShantiDraconis.Veritas.NumI.infinito_ne_zero
#print axioms ShantiDraconis.Veritas.qubit_V_F_I
#print axioms ShantiDraconis.Veritas.ZI.wick
#print axioms ShantiDraconis.Veritas.neg_e_i_vezes_conjugado
#print axioms ShantiDraconis.Veritas.eixo_e_reta_re_im
#print axioms ShantiDraconis.Veritas.cone_de_luz_iff
#print axioms ShantiDraconis.Veritas.eixo_e_cone_de_luz
#print axioms ShantiDraconis.Veritas.atrito_parado_iff
#print axioms ShantiDraconis.Veritas.qubit_no_eixo_e_I
#print axioms ShantiDraconis.Veritas.gato_e_I
#print axioms ShantiDraconis.Veritas.bell_partes_em_I
