import Mathlib

/-!
# 1. Arquivo
research/mcnf/catalog/TruthFamilies.lean
Single-file specification and implementation, MCNF truth-family model v1.

# 2. Definição
A behavior has an original Boolean, a target Boolean, a direction coefficient,
a strictly positive power order and a real evolution parameter t.
The signal is the complex-plane vector c + d*t^a, where c encodes the target.
The original Boolean and syntax are retained separately from the signal.
This is a proposed model, not a change to classical Boolean semantics.

# 3. Domínio
Original and target: Bool. Direction: five constructors listed below.
Order: positive real with proof. Time: real; t>0 is the valid signal domain.
Invalid time is represented by an explicit result constructor.
The signal need not lie in [0,1]; it is not a probability.

# 4. Direção
Complete direction constructor table:
positive = (1,0)
negative = (-1,0)
centered = (0,0)
imagPi = (0,pi)
angle(theta) = (cos(theta),sin(theta)), theta : Real.

# 5. Limites
For every positive a, t^a tends to zero as t tends to zero from the right.
Each primitive signal therefore tends to its target c.
Finite compositions using NOT, AND, OR preserve the endpoint by continuity
of complex polynomial operations. This analytical argument is not a checked
Lean limit theorem in this file.
A centered signal is constant; its perturbation has no finite leading order.
For a nonzero direction, the power order is a.

# 6. Operações
Complete Boolean tables, rows (a,b): (false,false), (false,true),
(true,false), (true,true).
AND: false,false,false,true.
OR: false,true,true,true.
NOT: false -> true; true -> false.
Every pair of signals x,y is combined by the same total polynomial formula:
NOT x = 1-x; AND(x,y)=xy; OR(x,y)=x+y-xy.
For complex coordinates (r,s),(u,v), multiplication is (ru-sv,rv+su).
Origin and target follow the same Boolean truth tables.
The expression grammar is closed under these three logical operations.
Ordinary numeric addition and division as Boolean-family operations:
Não se aplica. They require a separate numeric result type and are not
implicitly defined here.
Every match on Bool, Direction, Atom, and Expr has explicit constructors.
The evaluation result has two variants: defined and outsideDomain.
No implicit recovery from invalid input.

# 7. Condições de existência
The order exponent must be strictly positive. The signal requires t>0.
The syntax remains a valid object at any time, including invalid input.
All five atom constructors have explicit normalization:
bare: target=origin, centered, order 1.
selfDirected: target=origin, supplied direction and order.
towards: target supplied; direction is centered for equal Boolean endpoints,
positive for true->false, negative for false->true; supplied order.
suffixDirected: target, direction and order supplied.
prefixDirected: direction, target and order supplied.
The latter two preserve their distinct syntax even if signals coincide.

# 8. Relações
True^False- : original true, target false, coefficient -1, order 1; signal -t.
True^+False : original true, target false, coefficient +1, order 1; signal t.
True^° : original and target true, centered, signal 1.
True^pii : original and target true, coefficient pi*i, order 1; signal 1+pi*i*t.
False^True : original false, target true, coefficient -1, order 1; signal 1-t.
False^° : original and target false, centered, signal 0.
False^pii : original and target false, coefficient pi*i, signal pi*i*t.
True^pi : original and target true, coefficient +1, order pi; signal 1+t^pi.
False^pi : original and target false, coefficient +1, order pi; signal t^pi.
For t=1/10, the first two signals are -1/10 and 1/10, respectively.
The notation pii is defined here as a direction coefficient pi*i, not a power
pi^i. No interpretation of an arbitrary input string is inferred.
False^True and True^False describe target-annotated behavior, not proof of
either implication. The source Boolean and destination Boolean are distinct.
A positive signal is not automatically true.

# 9. Frequência
Indexed GitHub search sample across ShantiDraconis: true 202 whole-word
matches in 100 returned files; false 198 in 100 returned files. Deduplication
by URL and excerpt. Both queries are capped; comments and documents may count.
Frequency of the new parameterized aliases: not measured, not asserted zero.

# 10. Status Lean
Exhaustive definitions and theorem source below. Kernel compilation not
executed in this session. Axiom output must be inspected after compilation.
No placeholder proof terms are used. Analytical limits are not kernel-checked.

# 11. Ligação M-Core
Catalog: research/mcnf/catalog/registry.json (True and False base entries).
Prior model comparisons: conditional/I_PORTADORES.md.
This model is a new annotated Boolean carrier, not a claim that the existing
RI absorption algebra or its logical carrier is identical to this model.
No terminal gate is changed.

Total de campos exibidos: 11. Nenhum parâmetro foi omitido.
-/

namespace MCNF.TruthFamilies

structure PositiveOrder where
  exponent : ℝ
  positive : 0 < exponent

def orderOne : PositiveOrder := ⟨1, by norm_num⟩

noncomputable def orderPi : PositiveOrder :=
  ⟨Real.pi, Real.pi_pos⟩

noncomputable def orderSqrtTwo : PositiveOrder :=
  ⟨Real.sqrt 2, Real.sqrt_pos.2 (by norm_num)⟩

def orderReal (a : ℝ) (ha : 0 < a) : PositiveOrder := ⟨a, ha⟩

inductive Direction where
  | positive
  | negative
  | centered
  | imagPi
  | angle (theta : ℝ)

noncomputable def coefficient (d : Direction) : ℝ × ℝ :=
  match d with
  | .positive => (1, 0)
  | .negative => (-1, 0)
  | .centered => (0, 0)
  | .imagPi => (0, Real.pi)
  | .angle theta => (Real.cos theta, Real.sin theta)

def boolValue (b : Bool) : ℝ :=
  match b with
  | false => 0
  | true => 1

def boolNeg (b : Bool) : Bool :=
  match b with
  | false => true
  | true => false

def boolConj (a : Bool) (b : Bool) : Bool :=
  match a, b with
  | false, false => false
  | false, true => false
  | true, false => false
  | true, true => true

def boolDisj (a : Bool) (b : Bool) : Bool :=
  match a, b with
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => true

def transitionDirection (origin : Bool) (target : Bool) : Direction :=
  match origin, target with
  | false, false => .centered
  | false, true => .negative
  | true, false => .positive
  | true, true => .centered

inductive Atom where
  | bare (origin : Bool)
  | selfDirected (origin : Bool) (direction : Direction) (order : PositiveOrder)
  | towards (origin : Bool) (target : Bool) (order : PositiveOrder)
  | suffixDirected (origin : Bool) (target : Bool)
      (direction : Direction) (order : PositiveOrder)
  | prefixDirected (origin : Bool) (direction : Direction)
      (target : Bool) (order : PositiveOrder)

structure Spec where
  origin : Bool
  target : Bool
  direction : Direction
  order : PositiveOrder

def normalize (a : Atom) : Spec :=
  match a with
  | .bare b => ⟨b, b, .centered, orderOne⟩
  | .selfDirected b d p => ⟨b, b, d, p⟩
  | .towards b c p => ⟨b, c, transitionDirection b c, p⟩
  | .suffixDirected b c d p => ⟨b, c, d, p⟩
  | .prefixDirected b d c p => ⟨b, c, d, p⟩

inductive Expr where
  | atom (a : Atom)
  | neg (e : Expr)
  | conj (left : Expr) (right : Expr)
  | disj (left : Expr) (right : Expr)

structure Sample where
  origin : Bool
  target : Bool
  re : ℝ
  im : ℝ

noncomputable def atomSample (a : Atom) (t : ℝ) : Sample :=
  let s := normalize a
  let d := coefficient s.direction
  let p := Real.rpow t s.order.exponent
  ⟨s.origin, s.target, boolValue s.target + d.1 * p, d.2 * p⟩

def negSample (a : Sample) : Sample :=
  ⟨boolNeg a.origin, boolNeg a.target, 1 - a.re, -a.im⟩

def conjSample (a : Sample) (b : Sample) : Sample :=
  ⟨boolConj a.origin b.origin, boolConj a.target b.target,
    a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re⟩

def disjSample (a : Sample) (b : Sample) : Sample :=
  let p := conjSample a b
  ⟨boolDisj a.origin b.origin, boolDisj a.target b.target,
    a.re + b.re - p.re, a.im + b.im - p.im⟩

noncomputable def sampleCore (e : Expr) (t : ℝ) : Sample :=
  match e with
  | .atom a => atomSample a t
  | .neg a => negSample (sampleCore a t)
  | .conj a b => conjSample (sampleCore a t) (sampleCore b t)
  | .disj a b => disjSample (sampleCore a t) (sampleCore b t)

def projectTarget (e : Expr) : Bool :=
  match e with
  | .atom a => (normalize a).target
  | .neg a => boolNeg (projectTarget a)
  | .conj a b => boolConj (projectTarget a) (projectTarget b)
  | .disj a b => boolDisj (projectTarget a) (projectTarget b)

def projectOrigin (e : Expr) : Bool :=
  match e with
  | .atom a => (normalize a).origin
  | .neg a => boolNeg (projectOrigin a)
  | .conj a b => boolConj (projectOrigin a) (projectOrigin b)
  | .disj a b => boolDisj (projectOrigin a) (projectOrigin b)

inductive EvalResult where
  | defined (original : Expr) (value : Sample)
  | outsideDomain (original : Expr) (invalidTime : ℝ)

noncomputable def evaluate (e : Expr) (t : ℝ) : EvalResult := by
  classical
  exact if 0 < t then .defined e (sampleCore e t) else .outsideDomain e t

def trueFalseMinus : Expr :=
  .atom (.suffixDirected true false .negative orderOne)

def truePlusFalse : Expr :=
  .atom (.prefixDirected true .positive false orderOne)

def trueCentered : Expr :=
  .atom (.selfDirected true .centered orderOne)

def truePiI : Expr :=
  .atom (.selfDirected true .imagPi orderOne)

def falseTrue : Expr :=
  .atom (.towards false true orderOne)

def falseCentered : Expr :=
  .atom (.selfDirected false .centered orderOne)

def falsePiI : Expr :=
  .atom (.selfDirected false .imagPi orderOne)

noncomputable def truePi : Expr :=
  .atom (.selfDirected true .positive orderPi)

noncomputable def falsePi : Expr :=
  .atom (.selfDirected false .positive orderPi)

theorem eval_total (e : Expr) (t : ℝ) :
    ∃ result : EvalResult, evaluate e t = result :=
  ⟨evaluate e t, rfl⟩

theorem eval_valid (e : Expr) (t : ℝ) (ht : 0 < t) :
    evaluate e t = EvalResult.defined e (sampleCore e t) := by
  simp [evaluate, ht]

theorem eval_invalid (e : Expr) (t : ℝ) (ht : ¬ 0 < t) :
    evaluate e t = EvalResult.outsideDomain e t := by
  simp [evaluate, ht]

theorem target_sound (e : Expr) (t : ℝ) :
    (sampleCore e t).target = projectTarget e := by
  induction e with
  | atom a => rfl
  | neg a ih => simp [sampleCore, projectTarget, negSample, ih]
  | conj a b iha ihb =>
      simp [sampleCore, projectTarget, conjSample, iha, ihb]
  | disj a b iha ihb =>
      simp [sampleCore, projectTarget, disjSample, iha, ihb]

theorem origin_sound (e : Expr) (t : ℝ) :
    (sampleCore e t).origin = projectOrigin e := by
  induction e with
  | atom a => rfl
  | neg a ih => simp [sampleCore, projectOrigin, negSample, ih]
  | conj a b iha ihb =>
      simp [sampleCore, projectOrigin, conjSample, iha, ihb]
  | disj a b iha ihb =>
      simp [sampleCore, projectOrigin, disjSample, iha, ihb]

theorem bool_neg_involution (b : Bool) : boolNeg (boolNeg b) = b := by
  cases b <;> rfl

theorem bool_de_morgan (a : Bool) (b : Bool) :
    boolNeg (boolConj a b) = boolDisj (boolNeg a) (boolNeg b) := by
  cases a <;> cases b <;> rfl

theorem bool_conj_comm (a : Bool) (b : Bool) :
    boolConj a b = boolConj b a := by
  cases a <;> cases b <;> rfl

theorem bool_disj_comm (a : Bool) (b : Bool) :
    boolDisj a b = boolDisj b a := by
  cases a <;> cases b <;> rfl

theorem aliases_distinct_origin_target :
    projectOrigin trueFalseMinus = true ∧ projectTarget trueFalseMinus = false ∧
    projectOrigin falseTrue = false ∧ projectTarget falseTrue = true := by
  decide

end MCNF.TruthFamilies

#print axioms MCNF.TruthFamilies.eval_total
#print axioms MCNF.TruthFamilies.eval_valid
#print axioms MCNF.TruthFamilies.eval_invalid
#print axioms MCNF.TruthFamilies.target_sound
#print axioms MCNF.TruthFamilies.origin_sound
#print axioms MCNF.TruthFamilies.bool_neg_involution
#print axioms MCNF.TruthFamilies.bool_de_morgan
#print axioms MCNF.TruthFamilies.bool_conj_comm
#print axioms MCNF.TruthFamilies.bool_disj_comm
#print axioms MCNF.TruthFamilies.aliases_distinct_origin_target
