/-
  Aritmetica sem elemento zero. NAO COMPILADO.

  Um valor e um par (ordem o, coeficiente c), lido como f(ε) = c·ε^o + o(ε^o), ou `livre`.
    c ≠ 0 : termo          c = 0 : resto o(ε^o)
    o > 0 : forma de zero  o = 0 : finito          o < 0 : infinito
  Soma: a menor ordem vence; ordens iguais somam os coeficientes.
  Produto: soma as ordens e multiplica os coeficientes.
  Classe: ferramenta (aritmetica de termos principais, conhecida).
-/
import Mathlib

open Filter Topology
open scoped Classical

namespace SemZero

section Algebra

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]

def soma (p q : Γ × K) : Γ × K :=
  if p.1 < q.1 then p else if q.1 < p.1 then q else (p.1, p.2 + q.2)

def prod (p q : Γ × K) : Γ × K := (p.1 + q.1, p.2 * q.2)

theorem sl {a b : Γ} (h : a < b) (c d : K) : soma (a, c) (b, d) = (a, c) := by
  simp [soma, h]

theorem sg {a b : Γ} (h : b < a) (c d : K) : soma (a, c) (b, d) = (b, d) := by
  simp [soma, h, lt_asymm h]

theorem se (a : Γ) (c d : K) : soma (a, c) (a, d) = (a, c + d) := by
  simp [soma]

theorem pm (a b : Γ) (c d : K) : prod (a, c) (b, d) = (a + b, c * d) := rfl

theorem soma_comm (p q : Γ × K) : soma p q = soma q p := by
  obtain ⟨a, c⟩ := p
  obtain ⟨b, d⟩ := q
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [sl h, sg h]
  · simp only [se, add_comm]
  · simp only [sl h, sg h]

theorem soma_assoc (p q r : Γ × K) : soma (soma p q) r = soma p (soma q r) := by
  obtain ⟨a, c⟩ := p
  obtain ⟨b, d⟩ := q
  obtain ⟨e, f⟩ := r
  rcases lt_trichotomy a b with h1 | rfl | h1
  · rcases lt_trichotomy b e with h2 | rfl | h2
    · simp only [sl h1, sl h2, sl (h1.trans h2)]
    · simp only [sl h1, se]
    · simp only [sl h1, sg h2]
  · rcases lt_trichotomy a e with h2 | rfl | h2
    · simp only [se, sl h2]
    · simp only [se, add_assoc]
    · simp only [se, sg h2]
  · rcases lt_trichotomy b e with h2 | rfl | h2
    · simp only [sg h1, sl h2]
    · simp only [sg h1, se]
    · simp only [sg h1, sg h2, sg (h2.trans h1)]

theorem prod_comm' (p q : Γ × K) : prod p q = prod q p := by
  simp [prod, add_comm, mul_comm]

theorem prod_assoc' (p q r : Γ × K) : prod (prod p q) r = prod p (prod q r) := by
  simp [prod, add_assoc, mul_assoc]

theorem distributiva [IsOrderedAddMonoid Γ] (p q r : Γ × K) :
    prod p (soma q r) = soma (prod p q) (prod p r) := by
  obtain ⟨a, c⟩ := p
  obtain ⟨b, d⟩ := q
  obtain ⟨e, f⟩ := r
  rcases lt_trichotomy b e with h | rfl | h
  · have h' : a + b < a + e := (add_lt_add_iff_left a).mpr h
    simp only [sl h, pm, sl h']
  · simp only [se, pm, mul_add]
  · have h' : a + e < a + b := (add_lt_add_iff_left a).mpr h
    simp only [sg h, pm, sg h']

/-! ### Com o valor `livre` (absorvente) -/

abbrev G (K Γ : Type*) := Option (Γ × K)

def termo (c : K) (o : Γ) : G K Γ := some (o, c)
def resto (o : Γ) : G K Γ := some (o, 0)
def livre : G K Γ := none

def mais : G K Γ → G K Γ → G K Γ
  | some p, some q => some (soma p q)
  | _, _ => none

def vezes : G K Γ → G K Γ → G K Γ
  | some p, some q => some (prod p q)
  | _, _ => none

def oposto : G K Γ → G K Γ
  | some (a, c) => some (a, -c)
  | none => none

noncomputable def inverso : G K Γ → G K Γ
  | some (a, c) => if c = 0 then none else some (-a, c⁻¹)
  | none => none

theorem mais_comm (x y : G K Γ) : mais x y = mais y x := by
  cases x <;> cases y <;> simp [mais, soma_comm]

theorem mais_assoc (x y z : G K Γ) : mais (mais x y) z = mais x (mais y z) := by
  cases x <;> cases y <;> cases z <;> simp [mais, soma_assoc]

theorem vezes_comm (x y : G K Γ) : vezes x y = vezes y x := by
  cases x <;> cases y <;> simp [vezes, prod_comm']

theorem vezes_assoc (x y z : G K Γ) : vezes (vezes x y) z = vezes x (vezes y z) := by
  cases x <;> cases y <;> cases z <;> simp [vezes, prod_assoc']

theorem vezes_mais [IsOrderedAddMonoid Γ] (x y z : G K Γ) :
    vezes x (mais y z) = mais (vezes x y) (vezes x z) := by
  cases x <;> cases y <;> cases z <;> simp [mais, vezes, distributiva]

/-- Todo termo (c ≠ 0) tem inverso. -/
theorem vezes_inverso {c : K} (hc : c ≠ 0) (a : Γ) :
    vezes (termo c a) (inverso (termo c a)) = termo 1 0 := by
  simp [vezes, inverso, termo, prod, hc]

/-- `0/0` entre dois termos fica determinado. -/
theorem quociente (c : K) {d : K} (hd : d ≠ 0) (a b : Γ) :
    vezes (termo c a) (inverso (termo d b)) = termo (c * d⁻¹) (a - b) := by
  simp [vezes, inverso, termo, prod, hd, sub_eq_add_neg]

/-- O cancelamento produz um resto, nunca um numero zero. -/
theorem cancela (c : K) (a : Γ) : mais (termo c a) (oposto (termo c a)) = resto a := by
  simp [mais, oposto, termo, resto, se]

/-- **Nao existe elemento neutro da soma**, porque nao existe ordem maxima. -/
theorem sem_neutro [NoMaxOrder Γ] : ¬ ∃ z : G K Γ, ∀ x, mais x z = x := by
  rintro ⟨z, hz⟩
  cases z with
  | none =>
    have h := hz (some (0, 0))
    simp [mais] at h
  | some p =>
    obtain ⟨b, d⟩ := p
    obtain ⟨b', hb⟩ := exists_gt b
    have h := hz (some (b', 0))
    simp only [mais, sg hb, Option.some.injEq, Prod.mk.injEq] at h
    exact absurd h.1 hb.ne

end Algebra

/-! ## Correcao: as operacoes descrevem funcoes reais quando ε → 0⁺ -/

def Realiza : G ℝ ℤ → (ℝ → ℝ) → Prop
  | some (o, c), f => Tendsto (fun e => f e / e ^ o) (𝓝[>] 0) (𝓝 c)
  | none, _ => True

theorem pot_zero {n : ℤ} (hn : 0 < n) : Tendsto (fun e : ℝ => e ^ n) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  have hk : k ≠ 0 := by omega
  simp only [zpow_natCast]
  have h := (continuous_pow k).tendsto (0 : ℝ)
  rw [zero_pow hk] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem sobe {f : ℝ → ℝ} {L : ℝ} {a b : ℤ} (h : a < b)
    (hf : Tendsto (fun e => f e / e ^ b) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun e => f e / e ^ a) (𝓝[>] 0) (𝓝 0) := by
  have hp := hf.mul (pot_zero (sub_pos.mpr h))
  rw [mul_zero] at hp
  refine hp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  have ha : e ^ a ≠ 0 := (zpow_pos he a).ne'
  have hb : e ^ b ≠ 0 := (zpow_pos he b).ne'
  rw [zpow_sub₀ (ne_of_gt he)]
  field_simp
  try ring

theorem soma_lim {f g : ℝ → ℝ} {L M : ℝ} {a : ℤ}
    (hf : Tendsto (fun e => f e / e ^ a) (𝓝[>] 0) (𝓝 L))
    (hg : Tendsto (fun e => g e / e ^ a) (𝓝[>] 0) (𝓝 M)) :
    Tendsto (fun e => (f e + g e) / e ^ a) (𝓝[>] 0) (𝓝 (L + M)) := by
  simpa only [add_div] using hf.add hg

theorem prod_lim {f g : ℝ → ℝ} {L M : ℝ} {a b : ℤ}
    (hf : Tendsto (fun e => f e / e ^ a) (𝓝[>] 0) (𝓝 L))
    (hg : Tendsto (fun e => g e / e ^ b) (𝓝[>] 0) (𝓝 M)) :
    Tendsto (fun e => f e * g e / e ^ (a + b)) (𝓝[>] 0) (𝓝 (L * M)) := by
  refine (hf.mul hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  rw [zpow_add₀ (ne_of_gt he), div_mul_div_comm]

theorem vezes_correto {x y : G ℝ ℤ} {f g : ℝ → ℝ} (hf : Realiza x f) (hg : Realiza y g) :
    Realiza (vezes x y) (fun e => f e * g e) := by
  rcases x with _ | ⟨a, c⟩ <;> rcases y with _ | ⟨b, d⟩
  · trivial
  · trivial
  · trivial
  · exact prod_lim hf hg

theorem mais_correto {x y : G ℝ ℤ} {f g : ℝ → ℝ} (hf : Realiza x f) (hg : Realiza y g) :
    Realiza (mais x y) (fun e => f e + g e) := by
  rcases x with _ | ⟨a, c⟩ <;> rcases y with _ | ⟨b, d⟩
  · trivial
  · trivial
  · trivial
  · change Tendsto _ _ _ at hf
    change Tendsto _ _ _ at hg
    rcases lt_trichotomy a b with h | rfl | h
    · simp only [mais, sl h]
      change Tendsto _ _ _
      simpa using soma_lim hf (sobe h hg)
    · simp only [mais, se]
      exact soma_lim hf hg
    · simp only [mais, sg h]
      change Tendsto _ _ _
      simpa using soma_lim (sobe h hf) hg

/-- `resto 0` e exatamente "tende a zero". -/
theorem resto_zero_iff (f : ℝ → ℝ) :
    Realiza (resto 0) f ↔ Tendsto f (𝓝[>] 0) (𝓝 0) := by
  simp [Realiza, resto]

end SemZero

#print axioms SemZero.mais_assoc
#print axioms SemZero.vezes_mais
#print axioms SemZero.sem_neutro
#print axioms SemZero.mais_correto
#print axioms SemZero.vezes_correto
