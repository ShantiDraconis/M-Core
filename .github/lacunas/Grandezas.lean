/-
  Aritmetica sem elemento zero. NAO COMPILADO.
  Um valor e um termo principal c·ε^o (c ≠ 0), um resto o(ε^o), ou livre.
    o > 0 : forma de zero      o = 0 : finito nao nulo      o < 0 : infinito
  Classe: ferramenta (aritmetica de termos principais, conhecida).
-/
import Mathlib

open Filter Topology
open scoped Classical

namespace SemZero

inductive Grandeza (K Γ : Type*) [Field K] where
  | termo (c : Kˣ) (o : Γ)
  | resto (o : Γ)
  | livre

namespace Grandeza

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]

noncomputable def add : Grandeza K Γ → Grandeza K Γ → Grandeza K Γ
  | termo c a, termo d b =>
      if a < b then termo c a
      else if b < a then termo d b
      else if h : (c : K) + d ≠ 0 then termo (Units.mk0 _ h) a
      else resto a
  | termo c a, resto b => if a ≤ b then termo c a else resto b
  | resto b, termo c a => if a ≤ b then termo c a else resto b
  | resto a, resto b => resto (min a b)
  | livre, _ => livre
  | _, livre => livre

def mul : Grandeza K Γ → Grandeza K Γ → Grandeza K Γ
  | termo c a, termo d b => termo (c * d) (a + b)
  | termo _ a, resto b => resto (a + b)
  | resto a, termo _ b => resto (a + b)
  | resto a, resto b => resto (a + b)
  | livre, _ => livre
  | _, livre => livre

def neg : Grandeza K Γ → Grandeza K Γ
  | termo c a => termo (-c) a
  | resto a => resto a
  | livre => livre

def inv : Grandeza K Γ → Grandeza K Γ
  | termo c a => termo c⁻¹ (-a)
  | _ => livre

def um : Grandeza K Γ := termo 1 0

theorem add_comm' (x y : Grandeza K Γ) : add x y = add y x := by
  cases x with
  | termo c a =>
    cases y with
    | termo d b =>
      rcases lt_trichotomy a b with h | rfl | h
      · simp [add, h, lt_asymm h]
      · simp [add, add_comm]
      · simp [add, h, lt_asymm h]
    | resto b => simp [add]
    | livre => simp [add]
  | resto a => cases y <;> simp [add, min_comm]
  | livre => cases y <;> simp [add]

theorem mul_comm' (x y : Grandeza K Γ) : mul x y = mul y x := by
  cases x <;> cases y <;> simp [mul, mul_comm, add_comm]

theorem mul_assoc' (x y z : Grandeza K Γ) : mul (mul x y) z = mul x (mul y z) := by
  cases x <;> cases y <;> cases z <;> simp [mul, mul_assoc, add_assoc]

/-- Todo termo tem inverso: nao existe divisao por zero para termos. -/
theorem mul_inv_termo (c : Kˣ) (a : Γ) : mul (termo c a) (inv (termo c a)) = um := by
  simp [mul, inv, um]

/-- `0/0` entre duas formas de zero fica determinado. -/
theorem quociente (c d : Kˣ) (a b : Γ) :
    mul (termo c a) (inv (termo d b)) = termo (c * d⁻¹) (a - b) := by
  simp [mul, inv, sub_eq_add_neg]

/-- O cancelamento produz um resto, nunca um numero zero. -/
theorem cancela (c : Kˣ) (a : Γ) : add (termo c a) (neg (termo c a)) = resto a := by
  simp [add, neg]

/-- **Nao existe elemento neutro da soma.** -/
theorem sem_elemento_neutro [NoMaxOrder Γ] : ¬ ∃ z : Grandeza K Γ, ∀ x, add x z = x := by
  rintro ⟨z, hz⟩
  cases z with
  | termo d b =>
    have h := hz (termo d b)
    simp only [add, lt_irrefl, if_false] at h
    split at h
    · injection h with h1 _
      have h2 : (d : K) + d = d := congrArg Units.val h1
      exact d.ne_zero (add_left_cancel (h2.trans (add_zero _).symm))
    · exact Grandeza.noConfusion h
  | resto b =>
    obtain ⟨b', hb⟩ := exists_gt b
    have h := hz (termo 1 b')
    simp [add, not_le.mpr hb] at h
  | livre =>
    have h := hz (termo 1 0)
    simp [add] at h

end Grandeza

/-! ## Correcao: as operacoes descrevem funcoes reais quando ε → 0⁺ -/

open Grandeza

def Realiza : Grandeza ℝ ℤ → (ℝ → ℝ) → Prop
  | .termo c o, f => Tendsto (fun e => f e / e ^ o) (𝓝[>] 0) (𝓝 (c : ℝ))
  | .resto o, f => Tendsto (fun e => f e / e ^ o) (𝓝[>] 0) (𝓝 0)
  | .livre, _ => True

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
  have he0 : e ≠ 0 := ne_of_gt he
  have ha : e ^ a ≠ 0 := (zpow_pos he a).ne'
  have hb : e ^ b ≠ 0 := (zpow_pos he b).ne'
  rw [zpow_sub₀ he0]
  field_simp
  try ring

theorem desce {g : ℝ → ℝ} {a b : ℤ} (h : a ≤ b)
    (hg : Tendsto (fun e => g e / e ^ b) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e => g e / e ^ a) (𝓝[>] 0) (𝓝 0) := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact sobe h hg
  · exact hg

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

theorem mul_correto {x y : Grandeza ℝ ℤ} {f g : ℝ → ℝ} (hf : Realiza x f) (hg : Realiza y g) :
    Realiza (mul x y) (fun e => f e * g e) := by
  cases x <;> cases y <;> simp only [mul, Realiza] at hf hg ⊢
  · simpa using prod_lim hf hg
  · simpa using prod_lim hf hg
  · simpa using prod_lim hf hg
  · simpa using prod_lim hf hg

theorem add_correto {x y : Grandeza ℝ ℤ} {f g : ℝ → ℝ} (hf : Realiza x f) (hg : Realiza y g) :
    Realiza (add x y) (fun e => f e + g e) := by
  cases x with
  | livre => cases y <;> simp [add, Realiza]
  | termo c a =>
    cases y with
    | livre => simp [add, Realiza]
    | termo d b =>
      simp only [Realiza] at hf hg
      simp only [add]
      split_ifs with h1 h2 h3
      · simpa [Realiza] using soma_lim hf (sobe h1 hg)
      · simpa [Realiza] using soma_lim (sobe h2 hf) hg
      · have hab : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst hab
        simpa [Realiza] using soma_lim hf hg
      · have hab : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst hab
        have h0 : (c : ℝ) + d = 0 := not_not.mp h3
        simpa [Realiza, h0] using soma_lim hf hg
    | resto b =>
      simp only [Realiza] at hf hg
      simp only [add]
      split_ifs with h
      · simpa [Realiza] using soma_lim hf (desce h hg)
      · simpa [Realiza] using soma_lim (sobe (not_le.mp h) hf) hg
  | resto b =>
    cases y with
    | livre => simp [add, Realiza]
    | termo c a =>
      simp only [Realiza] at hf hg
      simp only [add]
      split_ifs with h
      · simpa [Realiza] using soma_lim (desce h hf) hg
      · simpa [Realiza] using soma_lim hf (sobe (not_le.mp h) hg)
    | resto a =>
      simp only [Realiza] at hf hg
      simp only [add, Realiza]
      simpa using soma_lim (desce (min_le_left b a) hf) (desce (min_le_right b a) hg)

/-- `resto 0` e exatamente "tende a zero" (a classe que faltava no B02). -/
theorem resto_zero_iff (f : ℝ → ℝ) : Realiza (.resto 0) f ↔ Tendsto f (𝓝[>] 0) (𝓝 0) := by
  simp [Realiza]

end SemZero

#print axioms SemZero.Grandeza.sem_elemento_neutro
#print axioms SemZero.add_correto
#print axioms SemZero.mul_correto
