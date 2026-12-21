import ATK.Veritas

/-!
# ATK — `NumI` e a wheel de frações: nada é esquecido

Compara a divisão sem truncamento de `ATK.Veritas` (`NumI`, `quociente`) com a wheel de frações de
Carlström (*Wheels – On Division by Zero*, Math. Struct. Comput. Sci. 14 (2004) 143–184).

* **Wheel de frações.** Pares `a : b` de inteiros com `a : b ∼ c : d ⟺ a·d = b·c`, e `0 : 0`
  equivalente só a si mesmo. Sobre `ℤ` isto é a wheel de frações de `ℚ` (todo `a : b` racional tem
  representante inteiro). `∞ = 1 : 0`, `⊥ = 0 : 0`, produto `(a : b)(c : d) = ac : bd`.
* **Morfismo** `phi : NumI Int → Par`: `val a ↦ a : 1`, `polo a ↦ a : 0`, `indet x ↦ 0 : 0`.
  `phi_mul`: `phi (x·y) = phi x · phi y` como **igualdade de pares** (não só equivalência).
* **Mesmos valores.** `0/0` e `0·∞` vão ambos a `⊥` (`phi_zero_div_zero`, `phi_zero_vezes_infinito`),
  e na wheel `0·∞ = ⊥` (`wheel_zero_vezes_infinito`); `0 ≠ 1` nos dois lados.
* **Não esquecimento.** A wheel identifica `1/0` com `2/0` e `indet Nada` com `indet Ambos`; `NumI`
  não (`nada_esquecido_polo`, `nada_esquecido_indet`). O numerador do polo e o vetor do
  indeterminado são recuperáveis (`numerador_polo`, `vetor_indet`), e o triplo
  `(phi x, numerador x, vetor x)` determina `x` (`nada_esquecido`): a imagem na wheel mais a
  proveniência registrada reconstrói o elemento.

O produto estendido `NumI.mul` e `infinito` repetem literalmente as definições da seção 10 do
lote 003 (`atk-kernel/mcnf/trabalho/lote-003/MC05.json`), que ainda não estão em `ATK/Veritas.lean`.

Só núcleo do Lean (sem Mathlib), sem `sorry`, sem `axiom`. Não é importado por `ATK.lean`.
-/

namespace ShantiDraconis.Veritas

namespace NumI

variable {α : Type} [DecidableEq α] [OfNat α 0] [OfNat α 1] [Mul α]

/-- O infinito: o polo de 1/0 (lote 003, seção 10). -/
def infinito : NumI α := polo 1

/-- Produto estendido (lote 003, seção 10): zero vezes polo é o indeterminado exato `I`. -/
def mul : NumI α → NumI α → NumI α
  | val a,   val b   => val (a * b)
  | val a,   polo b  => if a = 0 then indet I else polo (a * b)
  | polo a,  val b   => if b = 0 then indet I else polo (a * b)
  | polo a,  polo b  => polo (a * b)
  | indet x, _       => indet x
  | _,       indet y => indet y

/-- Numerador guardado por um polo. -/
def numerador : NumI α → Option α
  | polo a => some a
  | _      => none

/-- Vetor de evidência guardado por um indeterminado. -/
def vetor : NumI α → Option Ev
  | indet x => some x
  | _       => none

end NumI

namespace Wheel

/-- Par `num : den` da wheel de frações. -/
structure Par where
  num : Int
  den : Int
  deriving DecidableEq, Repr

/-- Produto da wheel: `(a : b)(c : d) = ac : bd`. -/
def Par.mul (p q : Par) : Par := ⟨p.num * q.num, p.den * q.den⟩

/-- O par `0 : 0`. -/
def Par.nulo (p : Par) : Prop := p.num = 0 ∧ p.den = 0

/-- Equivalência da wheel de frações: `a·d = b·c`, e `0 : 0` só equivale a si mesmo. -/
def Par.equiv (p q : Par) : Prop := p.num * q.den = p.den * q.num ∧ (p.nulo ↔ q.nulo)

def bot : Par := ⟨0, 0⟩
def inf : Par := ⟨1, 0⟩
def zero : Par := ⟨0, 1⟩
def one : Par := ⟨1, 1⟩

theorem equiv_refl (p : Par) : p.equiv p := ⟨Int.mul_comm _ _, Iff.rfl⟩

theorem equiv_symm {p q : Par} (h : p.equiv q) : q.equiv p := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2.symm⟩
  rw [Int.mul_comm q.num, Int.mul_comm q.den]
  exact h1.symm

/-- Transitividade (sobre ℤ, um domínio de integridade). -/
theorem equiv_trans {p q r : Par} (h : p.equiv q) (h' : q.equiv r) : p.equiv r := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ := (⟨p, q, r⟩ : Par × Par × Par)
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  refine ⟨?_, h2.trans h4⟩
  by_cases hq : q.nulo
  · have hp : p.nulo := h2.mpr hq
    have hr : r.nulo := h4.mp hq
    rw [hp.1, hp.2, hr.1, hr.2]
  · by_cases hd : q.den = 0
    · have hc : q.num ≠ 0 := fun hc => hq ⟨hc, hd⟩
      rw [hd, Int.mul_zero] at h1
      rw [hd, Int.zero_mul] at h3
      have hpd : p.den = 0 := by
        rcases Int.mul_eq_zero.mp h1.symm with h | h
        · exact h
        · exact absurd h hc
      have hrd : r.den = 0 := by
        rcases Int.mul_eq_zero.mp h3 with h | h
        · exact absurd h hc
        · exact h
      rw [hpd, hrd, Int.mul_zero, Int.zero_mul]
    · apply Int.eq_of_mul_eq_mul_right hd
      calc p.num * r.den * q.den = (p.num * q.den) * r.den := by
              rw [Int.mul_assoc, Int.mul_comm r.den, ← Int.mul_assoc]
        _ = (p.den * q.num) * r.den := by rw [h1]
        _ = p.den * (q.num * r.den) := by rw [Int.mul_assoc]
        _ = p.den * (q.den * r.num) := by rw [h3]
        _ = p.den * r.num * q.den := by
              rw [← Int.mul_assoc, Int.mul_assoc p.den, Int.mul_comm q.den, ← Int.mul_assoc]

/-- **Na wheel, `0 · ∞ = ⊥`.** -/
theorem wheel_zero_vezes_infinito : Par.mul zero inf = bot := by decide

/-- `0 ≠ 1` na wheel. -/
theorem wheel_zero_ne_one : ¬ Par.equiv zero one := by
  intro h
  exact absurd h.1 (by decide)

/-- `∞ ≠ 0` na wheel. -/
theorem wheel_inf_ne_zero : ¬ Par.equiv inf zero := by
  intro h
  exact absurd h.1 (by decide)

/-- A wheel identifica todos os `a : 0` com `a ≠ 0`. -/
theorem wheel_polos_identificados (a c : Int) (ha : a ≠ 0) (hc : c ≠ 0) :
    Par.equiv ⟨a, 0⟩ ⟨c, 0⟩ := by
  refine ⟨by simp, ?_⟩
  simp [Par.nulo, ha, hc]

end Wheel

open NumI Wheel

/-- **O morfismo** `NumI Int → wheel de frações`. -/
def phi : NumI Int → Par
  | .val a   => ⟨a, 1⟩
  | .polo a  => ⟨a, 0⟩
  | .indet _ => ⟨0, 0⟩

/-- **`phi` é multiplicativo**, como igualdade de pares. -/
theorem phi_mul (x y : NumI Int) : phi (NumI.mul x y) = Par.mul (phi x) (phi y) := by
  cases x with
  | val a =>
    cases y with
    | val b => simp [NumI.mul, phi, Par.mul]
    | polo b =>
      by_cases ha : a = 0
      · subst ha; simp [NumI.mul, phi, Par.mul]
      · simp [NumI.mul, phi, Par.mul, ha]
    | indet e => simp [NumI.mul, phi, Par.mul]
  | polo a =>
    cases y with
    | val b =>
      by_cases hb : b = 0
      · subst hb; simp [NumI.mul, phi, Par.mul]
      · simp [NumI.mul, phi, Par.mul, hb]
    | polo b => simp [NumI.mul, phi, Par.mul]
    | indet e => simp [NumI.mul, phi, Par.mul]
  | indet e => simp [NumI.mul, phi, Par.mul]

theorem phi_one : phi (NumI.val 1) = one := rfl

/-- `0/0` vai a `⊥`. -/
theorem phi_zero_div_zero : phi (NumI.quociente (0 : Int) 0) = bot := by
  simp [NumI.quociente, phi, bot]

/-- `0 · ∞` vai a `⊥`, o mesmo valor de `0/0`. -/
theorem phi_zero_vezes_infinito :
    phi (NumI.mul (NumI.val (0 : Int)) NumI.infinito) = bot := by
  simp [NumI.mul, NumI.infinito, phi, bot]

theorem phi_mesmo_valor :
    phi (NumI.quociente (0 : Int) 0) = phi (NumI.mul (NumI.val (0 : Int)) NumI.infinito) := by
  rw [phi_zero_div_zero, phi_zero_vezes_infinito]

/-- `a/0` vai a `a : 0`. -/
theorem phi_div_zero (a : Int) (ha : a ≠ 0) : phi (NumI.quociente a 0) = ⟨a, 0⟩ := by
  simp [NumI.quociente, phi, ha]

/-- Divisão exata: `phi (a/b) ∼ a : b` quando `b ≠ 0` e `b ∣ a`. -/
theorem phi_div_exata (a b : Int) (hb : b ≠ 0) (hd : b ∣ a) :
    Par.equiv (phi (NumI.quociente a b)) ⟨a, b⟩ := by
  simp only [NumI.quociente, hb, ite_false, phi]
  refine ⟨?_, ?_⟩
  · show a / b * b = 1 * a
    rw [Int.one_mul, Int.ediv_mul_cancel hd]
  · simp [Par.nulo, hb]

/-- **Nada é esquecido (polos):** a wheel identifica `1/0` e `2/0`; `NumI` os distingue. -/
theorem nada_esquecido_polo :
    ∃ x y : NumI Int, x ≠ y ∧ Par.equiv (phi x) (phi y) ∧
      NumI.numerador x ≠ NumI.numerador y :=
  ⟨.polo 1, .polo 2, by simp, wheel_polos_identificados 1 2 (by decide) (by decide), by
    simp [NumI.numerador]⟩

/-- **Nada é esquecido (indeterminados):** `indet Nada` e `indet Ambos` têm a mesma imagem `⊥`, mas
são distintos e o vetor de cada um é recuperável. -/
theorem nada_esquecido_indet :
    ∃ x y : NumI Int, x ≠ y ∧ phi x = phi y ∧ NumI.vetor x ≠ NumI.vetor y :=
  ⟨.indet Nada, .indet Ambos, by simp [Nada, Ambos], rfl, by simp [NumI.vetor, Nada, Ambos]⟩

theorem numerador_polo (a : Int) : NumI.numerador (NumI.polo a) = some a := rfl

theorem vetor_indet (x : Ev) : NumI.vetor (NumI.indet x : NumI Int) = some x := rfl

/-- O vetor de `0/0` é recuperável: é `I`. -/
theorem vetor_zero_div_zero : NumI.vetor (NumI.quociente (0 : Int) 0) = some I := by
  simp [NumI.quociente, NumI.vetor]

/-- **Nada é esquecido:** a imagem na wheel junto com a proveniência registrada (numerador do
polo, vetor do indeterminado) determina o elemento de `NumI`. -/
theorem nada_esquecido (x y : NumI Int)
    (h0 : phi x = phi y) (h1 : NumI.numerador x = NumI.numerador y)
    (h2 : NumI.vetor x = NumI.vetor y) : x = y := by
  cases x <;> cases y <;> simp_all [phi, NumI.numerador, NumI.vetor]

/-- O que `phi` manda em `⊥`: exatamente os indeterminados e o polo de `0`. -/
theorem phi_eq_bot_iff (x : NumI Int) :
    phi x = bot ↔ x = NumI.polo 0 ∨ ∃ e, x = NumI.indet e := by
  cases x <;> simp [phi, bot]

end ShantiDraconis.Veritas

#print axioms ShantiDraconis.Veritas.Wheel.equiv_trans
#print axioms ShantiDraconis.Veritas.phi_mul
#print axioms ShantiDraconis.Veritas.phi_mesmo_valor
#print axioms ShantiDraconis.Veritas.phi_div_exata
#print axioms ShantiDraconis.Veritas.Wheel.wheel_zero_vezes_infinito
#print axioms ShantiDraconis.Veritas.Wheel.wheel_zero_ne_one
#print axioms ShantiDraconis.Veritas.Wheel.wheel_polos_identificados
#print axioms ShantiDraconis.Veritas.nada_esquecido_polo
#print axioms ShantiDraconis.Veritas.nada_esquecido_indet
#print axioms ShantiDraconis.Veritas.nada_esquecido
#print axioms ShantiDraconis.Veritas.phi_eq_bot_iff
#print axioms ShantiDraconis.Veritas.vetor_zero_div_zero
