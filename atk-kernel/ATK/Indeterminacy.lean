import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Order.Field

/-!
# ATK — Indeterminações como pontos de 3 estados (formalização da proposta do autor)

A proposta: cada indeterminação é um **ponto com 3 estados**; as interações entre pontos são
de novo pontos com 3 estados (ou mais); o estado é **resolvido e medido por L'Hôpital**, e a
medida é uma **constante**. Aqui isso vira matemática verificada pelo kernel do Lean:

1. `Ponto` = germe orientado `a·tᵐ` (a ≠ 0, m ∈ ℤ) em `t → 0⁺`, com 3 estados
   (`zero`, `finito`, `infinito`) decididos pela ordem `m`.
   Interações (`mul`, `div`, `inv`) fecham: produto e quociente de pontos são pontos.
2. Medida: quando o estado do quociente é `finito`, o limite existe e vale a constante `a/b`
   (`medida_finita`). Versão L'Hôpital: `f(0)=g(0)=0`, `f'(0)=a`, `g'(0)=b≠0` ⇒ `f/g → a/b`
   (`lhopital_mede`). Para `0⁰`: `(tᵐ)^(c/|log t|) = e^(−mc)` exatamente — a forma mede a
   multiplicidade `m` como constante (`zero_pow_zero_mede`).
3. `0/0` sozinho não tem valor: os 3 estados ocorrem (`zero_div_zero_tres_estados`) e todo
   real é limite de algum `0/0` (`zero_div_zero_qualquer_valor`). A informação está na ordem.
4. A constante `I = 0 ⊘ 0` existe numa extensão (`RI = Option ℝ`), preserva ℝ, é absorvente,
   não admite cancelamento e é incompatível com as leis de anel.
5. Lógica de 4 estados (Belnap): contradição local sem explosão.
6. Certificado de fechamento: `ClosedMath P ↔ P` — uma flag booleana não é prova.

## O que o kernel também prova (limites honestos)

* `RH_I_iff`: a Hipótese de Riemann reescrita na extensão com `I` **é** a Hipótese de Riemann;
  a constante `I` não move nenhum zero.
* `sem_cancelamento`: `I·D = I·0` para todo `D`, logo nenhuma regra com `I` deduz `D = 0`.
* `monotona_nao_basta`: decrescer e ser positiva não dá `D_N → 0` nem majorante `K/log(N+2)`.

Portanto este módulo **não altera `OPEN_MATH`**: é infraestrutura certificada, não produtor
de nenhuma das obrigações O1–O8.
-/

open Filter Topology Set

namespace ATK.Indeterminacy

/-! ## 1. Pontos de 3 estados -/

/-- Os 3 estados de um ponto singular em `t → 0⁺`. -/
inductive Estado
  | zero
  | finito
  | infinito
  deriving DecidableEq, Repr

/-- Estado decidido pela ordem `m` do germe `tᵐ`. -/
def estadoOrdem (m : ℤ) : Estado :=
  if 0 < m then .zero else if m = 0 then .finito else .infinito

/-- Ponto singular orientado: o germe `a·tᵐ`, com coeficiente `a ≠ 0` e ordem `m ∈ ℤ`. -/
structure Ponto where
  a : ℝ
  m : ℤ
  a_ne : a ≠ 0

namespace Ponto

/-- Estado do ponto. -/
def estado (p : Ponto) : Estado := estadoOrdem p.m

/-- O germe representado. -/
noncomputable def germe (p : Ponto) (t : ℝ) : ℝ := p.a * t ^ p.m

/-- Interação produto. -/
def mul (p q : Ponto) : Ponto := ⟨p.a * q.a, p.m + q.m, mul_ne_zero p.a_ne q.a_ne⟩

/-- Interação quociente. -/
noncomputable def div (p q : Ponto) : Ponto := ⟨p.a / q.a, p.m - q.m, div_ne_zero p.a_ne q.a_ne⟩

/-- Inversão (troca numerador e denominador). -/
noncomputable def inv (p : Ponto) : Ponto := ⟨p.a⁻¹, -p.m, inv_ne_zero p.a_ne⟩

/-- Unidade. -/
def um : Ponto := ⟨1, 0, one_ne_zero⟩

theorem germe_mul (p q : Ponto) {t : ℝ} (ht : t ≠ 0) :
    (p.mul q).germe t = p.germe t * q.germe t := by
  simp only [germe, mul, zpow_add₀ ht]
  ring

theorem germe_div (p q : Ponto) {t : ℝ} (ht : t ≠ 0) :
    (p.div q).germe t = p.germe t / q.germe t := by
  simp only [germe, div, zpow_sub₀ ht]
  field_simp

theorem germe_inv (p : Ponto) (t : ℝ) : p.inv.germe t = (p.germe t)⁻¹ := by
  simp only [germe, inv, zpow_neg, mul_inv]

theorem mul_inv_eq_um (p : Ponto) : p.mul p.inv = um := by
  simp only [mul, inv, um, add_neg_cancel, mul_inv_cancel₀ p.a_ne]

theorem estadoOrdem_zero_iff (m : ℤ) : estadoOrdem m = .zero ↔ 0 < m := by
  unfold estadoOrdem
  by_cases h1 : 0 < m
  · simp [h1]
  · by_cases h2 : m = 0 <;> simp [h2]

theorem estadoOrdem_finito_iff (m : ℤ) : estadoOrdem m = .finito ↔ m = 0 := by
  unfold estadoOrdem
  by_cases h1 : 0 < m
  · simp [h1]; omega
  · by_cases h2 : m = 0 <;> simp [h1, h2]

theorem estadoOrdem_infinito_iff (m : ℤ) : estadoOrdem m = .infinito ↔ m < 0 := by
  unfold estadoOrdem
  by_cases h1 : 0 < m
  · simp [h1]; omega
  · by_cases h2 : m = 0
    · simp [h2]
    · simp [h1, h2]; omega

/-- O estado do quociente é decidido pela ordem relativa `m − n` (3 casos). -/
theorem estado_div_zero_iff (p q : Ponto) : (p.div q).estado = .zero ↔ q.m < p.m := by
  show estadoOrdem (p.m - q.m) = .zero ↔ _
  rw [estadoOrdem_zero_iff]; omega

theorem estado_div_finito_iff (p q : Ponto) : (p.div q).estado = .finito ↔ p.m = q.m := by
  show estadoOrdem (p.m - q.m) = .finito ↔ _
  rw [estadoOrdem_finito_iff]; omega

theorem estado_div_infinito_iff (p q : Ponto) : (p.div q).estado = .infinito ↔ p.m < q.m := by
  show estadoOrdem (p.m - q.m) = .infinito ↔ _
  rw [estadoOrdem_infinito_iff]; omega

/-- Inverter troca `zero` ↔ `infinito` e fixa `finito`. -/
theorem estado_inv_infinito_iff (p : Ponto) : p.inv.estado = .infinito ↔ p.estado = .zero := by
  show estadoOrdem (-p.m) = .infinito ↔ estadoOrdem p.m = .zero
  rw [estadoOrdem_infinito_iff, estadoOrdem_zero_iff]; omega

theorem estado_inv_zero_iff (p : Ponto) : p.inv.estado = .zero ↔ p.estado = .infinito := by
  show estadoOrdem (-p.m) = .zero ↔ estadoOrdem p.m = .infinito
  rw [estadoOrdem_zero_iff, estadoOrdem_infinito_iff]; omega

theorem estado_inv_finito_iff (p : Ponto) : p.inv.estado = .finito ↔ p.estado = .finito := by
  show estadoOrdem (-p.m) = .finito ↔ estadoOrdem p.m = .finito
  rw [estadoOrdem_finito_iff, estadoOrdem_finito_iff]; omega

/-! ### Medida (a constante) -/

/-- **Medida no estado finito**: se as ordens coincidem, `p/q → a/b`. -/
theorem medida_finita (p q : Ponto) (h : p.m = q.m) :
    Tendsto (fun t => p.germe t / q.germe t) (𝓝[>] 0) (𝓝 (p.a / q.a)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ^ q.m ≠ 0 := zpow_ne_zero _ (ne_of_gt ht)
  simp only [germe, h]
  rw [mul_div_mul_right _ _ ht0]

/-- Estado `zero` significa de fato `germe → 0`. -/
theorem estado_zero_tendsto (p : Ponto) (h : 0 < p.m) :
    Tendsto p.germe (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => t ^ p.m) 0 := continuousAt_zpow₀ 0 p.m (Or.inr h.le)
  have h0 : (0 : ℝ) ^ p.m = 0 := zero_zpow _ (ne_of_gt h)
  have : Tendsto (fun t : ℝ => p.a * t ^ p.m) (𝓝 0) (𝓝 (p.a * (0 : ℝ) ^ p.m)) :=
    tendsto_const_nhds.mul hc.tendsto
  rw [h0, mul_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- Estado `infinito` (com `a > 0`) significa `germe → +∞`. -/
theorem estado_infinito_tendsto (p : Ponto) (h : p.m < 0) (ha : 0 < p.a) :
    Tendsto p.germe (𝓝[>] 0) atTop := by
  set n : ℕ := (-p.m).toNat with hn
  have hnpos : 0 < n := by omega
  have hm : p.m = -(n : ℤ) := by omega
  have hpow : Tendsto (fun t : ℝ => t ^ n) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun t : ℝ => t ^ n) (𝓝 0) (𝓝 ((0 : ℝ) ^ n)) :=
        (continuous_pow n).continuousAt.tendsto
      rw [zero_pow (ne_of_gt hnpos)] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_pos (show (0 : ℝ) < t from ht) n
  have hinv : Tendsto (fun t : ℝ => (t ^ n)⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.comp hpow
  have := hinv.const_mul_atTop ha
  refine this.congr' ?_
  filter_upwards with t
  simp only [germe, hm, zpow_neg, zpow_natCast]

end Ponto

/-- **`0/0` tem os 3 estados**: o estado do numerador e do denominador não decide o quociente. -/
theorem zero_div_zero_tres_estados (e : Estado) :
    ∃ p q : Ponto, p.estado = .zero ∧ q.estado = .zero ∧ (p.div q).estado = e := by
  cases e
  · exact ⟨⟨1, 2, one_ne_zero⟩, ⟨1, 1, one_ne_zero⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨1, 1, one_ne_zero⟩, ⟨1, 1, one_ne_zero⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨1, 1, one_ne_zero⟩, ⟨1, 2, one_ne_zero⟩, by decide, by decide, by decide⟩

/-- **`∞/∞` também tem os 3 estados.** -/
theorem inf_div_inf_tres_estados (e : Estado) :
    ∃ p q : Ponto, p.estado = .infinito ∧ q.estado = .infinito ∧ (p.div q).estado = e := by
  cases e
  · exact ⟨⟨1, -1, one_ne_zero⟩, ⟨1, -2, one_ne_zero⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨1, -1, one_ne_zero⟩, ⟨1, -1, one_ne_zero⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨1, -2, one_ne_zero⟩, ⟨1, -1, one_ne_zero⟩, by decide, by decide, by decide⟩

/-- **Todo real é a medida de algum `0/0`**: não existe um valor universal para `0/0`. -/
theorem zero_div_zero_qualquer_valor (c : ℝ) :
    ∃ f g : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧ Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => f t / g t) (𝓝[>] 0) (𝓝 c) := by
  refine ⟨fun t => c * t, fun t => t, ?_, ?_, ?_⟩
  · have : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 (c * 0)) := tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  · exact tendsto_id.mono_left nhdsWithin_le_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mul_div_assoc, div_self (ne_of_gt ht), mul_one]

/-- Perda de informação: só o limite não distingue `t` de `t²`, mas a razão distingue. -/
theorem limite_perde_ordem :
    let p : Ponto := ⟨1, 1, one_ne_zero⟩
    let q : Ponto := ⟨1, 2, one_ne_zero⟩
    p.estado = q.estado ∧ p.m ≠ q.m ∧ (q.div p).estado = .zero ∧ (p.div q).estado = .infinito := by
  decide

/-! ## 2. L'Hôpital como medida -/

/-- **L'Hôpital mede `0/0`**: `f(0) = g(0) = 0`, `f'(0) = a`, `g'(0) = b ≠ 0` ⇒ `f/g → a/b`. -/
theorem lhopital_mede {f g : ℝ → ℝ} {a b : ℝ} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) (hb : b ≠ 0) :
    Tendsto (fun t => f t / g t) (𝓝[≠] 0) (𝓝 (a / b)) := by
  have h1 := hasDerivAt_iff_tendsto_slope.mp hf
  have h2 := hasDerivAt_iff_tendsto_slope.mp hg
  refine (h1.div h2 hb).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  show slope f 0 t / slope g 0 t = f t / g t
  rw [slope_def_field, slope_def_field, hf0, hg0, sub_zero, sub_zero, sub_zero]
  exact div_div_div_cancel_right₀ ht0 _ _

/-- Exemplo medido: `(eᵗ − 1)/t → 1`. -/
theorem exp_sub_one_div_mede :
    Tendsto (fun t => (Real.exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
  have hf : HasDerivAt (fun t => Real.exp t - 1) 1 0 := by
    simpa using (Real.hasDerivAt_exp 0).sub_const 1
  have := lhopital_mede (f := fun t => Real.exp t - 1) (g := id) (by simp) rfl hf
    (hasDerivAt_id 0) one_ne_zero
  simpa using this

/-- **`0⁰` mede a multiplicidade**: para `t ∈ (0,1)`, `(tᵐ)^(c/(−log t)) = e^(−mc)` exatamente. -/
theorem zero_pow_zero_mede (m : ℕ) (c : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (t ^ m) ^ (c / -Real.log t) = Real.exp (-(m * c)) := by
  have hlog : Real.log t ≠ 0 := ne_of_lt (Real.log_neg ht0 ht1)
  rw [Real.rpow_def_of_pos (pow_pos ht0 m), Real.log_pow]
  congr 1
  field_simp

/-- Versão limite: a forma `0⁰` acima tende à constante `e^(−mc)`. -/
theorem zero_pow_zero_tendsto (m : ℕ) (c : ℝ) :
    Tendsto (fun t : ℝ => (t ^ m) ^ (c / -Real.log t)) (𝓝[>] 0) (𝓝 (Real.exp (-(m * c)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact (zero_pow_zero_mede m c ht.1 ht.2).symm

/-! ## 3. A constante `I = 0 ⊘ 0` -/

/-- Typed indeterminacy is a constructor, not an absent or null value. -/
inductive ExactValue (α : Type*) where
  | determined : α → ExactValue α
  | indeterminate : ExactValue α

abbrev RI := ExactValue ℝ

/-- Exact correspondence with the prior Option representation, for compatibility. -/
def exactValueEquivOption (α : Type*) : ExactValue α ≃ Option α where
  toFun
    | .determined a => some a
    | .indeterminate => none
  invFun
    | some a => .determined a
    | none => .indeterminate
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

/-- A constante `I`. -/
def I : RI := .indeterminate

/-- Inclusão de ℝ. -/
def ι (x : ℝ) : RI := .determined x

/-- Divisão estendida: total, com `x ⊘ 0 = I`. -/
noncomputable def divI : RI → RI → RI
  | .determined a, .determined b => if b = 0 then .indeterminate else .determined (a / b)
  | _, _ => .indeterminate

/-- Soma estendida (`I` absorvente). -/
def addI : RI → RI → RI
  | .determined a, .determined b => .determined (a + b)
  | _, _ => .indeterminate

/-- Produto estendido (`I` absorvente). -/
def mulI : RI → RI → RI
  | .determined a, .determined b => .determined (a * b)
  | _, _ => .indeterminate

/-- The new constructors preserve each original operation exactly. -/
theorem divI_legacy (x y : RI) :
    exactValueEquivOption ℝ (divI x y) =
      (match exactValueEquivOption ℝ x, exactValueEquivOption ℝ y with
       | some a, some b => if b = 0 then none else some (a/b)
       | _, _ => none) := by
  cases x with
  | indeterminate => cases y <;> rfl
  | determined a =>
    cases y with
    | indeterminate => rfl
    | determined b => by_cases h : b = 0 <;> simp [divI, exactValueEquivOption, h]

theorem addI_legacy (x y : RI) :
    exactValueEquivOption ℝ (addI x y) =
      (match exactValueEquivOption ℝ x, exactValueEquivOption ℝ y with
       | some a, some b => some (a+b)
       | _, _ => none) := by
  cases x <;> cases y <;> rfl

theorem mulI_legacy (x y : RI) :
    exactValueEquivOption ℝ (mulI x y) =
      (match exactValueEquivOption ℝ x, exactValueEquivOption ℝ y with
       | some a, some b => some (a*b)
       | _, _ => none) := by
  cases x <;> cases y <;> rfl

/-- **`0 ⊘ 0 = I`.** -/
theorem zero_divI_zero : divI (ι 0) (ι 0) = I := by simp [divI, ι, I]

theorem divI_of_ne {a b : ℝ} (hb : b ≠ 0) : divI (ι a) (ι b) = ι (a / b) := by
  simp [divI, ι, hb]

theorem ι_injective : Function.Injective ι := by intro a b h; exact ExactValue.determined.inj h

theorem I_ne_ι (x : ℝ) : I ≠ ι x := by simp [I, ι]

theorem ι_add (a b : ℝ) : ι (a + b) = addI (ι a) (ι b) := rfl

theorem ι_mul (a b : ℝ) : ι (a * b) = mulI (ι a) (ι b) := rfl

theorem mulI_I (x : RI) : mulI I x = I := by cases x <;> rfl

theorem addI_I (x : RI) : addI I x = I := by cases x <;> rfl

/-- **Sem cancelamento**: `I·D = I·0` para todo `D` — nenhuma regra com `I` força `D = 0`. -/
theorem sem_cancelamento (d : ℝ) : mulI I (ι d) = mulI I (ι 0) := rfl

/-- **Incompatível com anel**: em anel `0·x = 0`; aqui `0·I = I ≠ 0`. -/
theorem nao_anel : mulI (ι 0) I ≠ ι 0 := by
  unfold mulI ι I; simp

/-- Hipótese de Riemann enunciada na extensão com `I` (zeros lidos via `ι`). -/
def RiemannHypothesisI : Prop :=
  ∀ s : ℂ, (ExactValue.determined (riemannZeta s) : ExactValue ℂ) = ExactValue.determined 0 →
    (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2

/-- **A constante `I` não move nenhum zero**: RH na extensão é exatamente RH. -/
theorem RH_I_iff : RiemannHypothesisI ↔ RiemannHypothesis := by
  constructor
  · intro h s hs htriv hs1
    exact h s (congrArg ExactValue.determined hs) htriv hs1
  · intro h s hs htriv hs1
    exact h s (ExactValue.determined.inj hs) htriv hs1

/-! ## 4. Lógica de 4 estados (Belnap–Dunn) -/

/-- Estado de evidência: (positiva, negativa). -/
structure Quatro where
  pos : Bool
  neg : Bool
  deriving DecidableEq, Repr

namespace Quatro

def T : Quatro := ⟨true, false⟩
def F : Quatro := ⟨false, true⟩
def B : Quatro := ⟨true, true⟩
def N : Quatro := ⟨false, false⟩

/-- Negação troca as componentes. -/
def nao (s : Quatro) : Quatro := ⟨s.neg, s.pos⟩

/-- Acúmulo de evidência. -/
def junta (s r : Quatro) : Quatro := ⟨s.pos || r.pos, s.neg || r.neg⟩

/-- Designado = tem evidência positiva. -/
def designado (s : Quatro) : Prop := s.pos = true

instance : DecidablePred designado := fun s => inferInstanceAs (Decidable (s.pos = true))

theorem nao_B : nao B = B := rfl
theorem nao_N : nao N = N := rfl
theorem nao_T : nao T = F := rfl
theorem nao_nao (s : Quatro) : nao (nao s) = s := rfl

theorem junta_comm (s r : Quatro) : junta s r = junta r s := by
  cases s; cases r; simp [junta, Bool.or_comm]

theorem junta_assoc (s r u : Quatro) : junta (junta s r) u = junta s (junta r u) := by
  cases s; cases r; cases u; simp [junta, Bool.or_assoc]

theorem junta_idem (s : Quatro) : junta s s = s := by
  cases s; simp [junta]

/-- **Sem explosão**: `P` e `¬P` designados (estado `B`) não tornam `Q` designado. -/
theorem nao_explode : ∃ p q : Quatro, designado p ∧ designado (nao p) ∧ ¬ designado q :=
  ⟨B, F, rfl, rfl, by decide⟩

end Quatro

/-! ## 5. Certificado de fechamento -/

/-- Um certificado de `P` contém uma prova de `P` (nada mais, nada menos). -/
structure Certificado (P : Prop) : Prop where
  prova : P

/-- Fechamento certificado. -/
def ClosedMath (P : Prop) : Prop := Certificado P

/-- **`ClosedMath P ↔ P`**: fechar é provar. -/
theorem closedMath_iff (P : Prop) : ClosedMath P ↔ P :=
  ⟨fun h => h.prova, fun h => ⟨h⟩⟩

/-- Fechado e refutado ao mesmo tempo é impossível (no nível de prova). -/
theorem closed_e_refutado_impossivel (P : Prop) : ¬ (ClosedMath P ∧ ClosedMath (¬ P)) :=
  fun ⟨h1, h2⟩ => h2.prova h1.prova

/-- A flag booleana `CLOSED_MATH := !false`. -/
def flagClosedMath : Bool := !false

/-- **Flag não é prova**: a flag vale `true`, e mesmo assim `False` não está fechado. -/
theorem flag_nao_e_prova : flagClosedMath = true ∧ ¬ ClosedMath False :=
  ⟨rfl, fun h => h.prova⟩

/-! ## 6. Rota de Riemann: o que o kernel fecha e o que não -/

/-- Melhor coeficiente para um gerador: `E(c) = 1 − 2bc + ac²` com `a > 0`. -/
theorem um_gerador_quadrado {a b : ℝ} (ha : 0 < a) (c : ℝ) :
    1 - 2 * b * c + a * c ^ 2 = (1 - b ^ 2 / a) + a * (c - b / a) ^ 2 := by
  field_simp
  ring

theorem um_gerador_otimo {a b : ℝ} (ha : 0 < a) (c : ℝ) :
    1 - 2 * b * (b / a) + a * (b / a) ^ 2 ≤ 1 - 2 * b * c + a * c ^ 2 := by
  rw [um_gerador_quadrado ha c, um_gerador_quadrado ha (b / a), sub_self]
  have : 0 ≤ a * (c - b / a) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  nlinarith

/-- Majorante logarítmico ⇒ limite zero (para qualquer sequência não negativa). -/
theorem log_majorante_tendsto {D : ℕ → ℝ} (h0 : ∀ N, 0 ≤ D N)
    (h : ∃ K : ℝ, ∀ N : ℕ, D N ≤ K / Real.log ((N : ℝ) + 2)) : Tendsto D atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := h
  have hlog : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hlog) h0 hK

/-- Sequência-teste: decrescente e positiva, com limite `1/2`. -/
noncomputable def Dteste (N : ℕ) : ℝ := 1 / 2 + 1 / (2 * ((N : ℝ) + 1))

/-- **Monotonicidade não basta**: `Dteste` é antítona e não negativa, mas não tende a 0 e não
admite majorante `K / log(N+2)`. -/
theorem monotona_nao_basta :
    Antitone Dteste ∧ (∀ N, 0 ≤ Dteste N) ∧ ¬ Tendsto Dteste atTop (𝓝 0) ∧
      ¬ ∃ K : ℝ, ∀ N : ℕ, Dteste N ≤ K / Real.log ((N : ℝ) + 2) := by
  have hge : ∀ N, (1 : ℝ) / 2 ≤ Dteste N := fun N => by
    unfold Dteste; have : 0 ≤ 1 / (2 * ((N : ℝ) + 1)) := by positivity
    linarith
  have hnt : ¬ Tendsto Dteste atTop (𝓝 0) := fun ht => by
    have := ge_of_tendsto' ht hge; norm_num at this
  refine ⟨?_, fun N => le_trans (by norm_num) (hge N), hnt, ?_⟩
  · intro m n hmn
    unfold Dteste
    have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h1 : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    have h2 : 2 * ((m : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) := by linarith
    have := one_div_le_one_div_of_le h1 h2
    linarith
  · intro hK
    exact hnt (log_majorante_tendsto (fun N => le_trans (by norm_num) (hge N)) hK)


/-- An actual trajectory with a certified dominant monomial, not merely
    a nominal zero/infinity or an arbitrary selected scale. -/
structure GermWithScale where
  trajectory : ℝ → ℝ
  scale : Ponto
  normalized : Tendsto (fun t => trajectory t / scale.germe t) (𝓝[>] (0:ℝ)) (𝓝 1)

namespace GermWithScale

theorem scale_ne (p : GermWithScale) {t : ℝ} (ht : 0<t) : p.scale.germe t ≠ 0 :=
  mul_ne_zero p.scale.a_ne (zpow_ne_zero _ ht.ne')

theorem normalized_eventually_positive (p : GermWithScale) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < p.trajectory t / p.scale.germe t :=
  p.normalized.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))

theorem trajectory_eventually_nonzero (p : GermWithScale) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), p.trajectory t ≠ 0 := by
  filter_upwards [p.normalized_eventually_positive] with t ht
  intro h
  rw [h,zero_div] at ht
  exact (lt_irrefl _ ht)

noncomputable def mul (p q : GermWithScale) : GermWithScale where
  trajectory := fun t => p.trajectory t*q.trajectory t
  scale := p.scale.mul q.scale
  normalized := by
    have h := p.normalized.mul q.normalized
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    rw [Ponto.germe_mul _ _ ht'.ne']
    exact div_mul_div_comm (p.trajectory t) (p.scale.germe t) (q.trajectory t) (q.scale.germe t)

noncomputable def div (p q : GermWithScale) : GermWithScale where
  trajectory := fun t => p.trajectory t/q.trajectory t
  scale := p.scale.div q.scale
  normalized := by
    have h := p.normalized.div q.normalized (one_ne_zero : (1:ℝ) ≠ 0)
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin,q.trajectory_eventually_nonzero] with t ht hq
    have ht' : 0<t := ht
    show (p.trajectory t / p.scale.germe t) / (q.trajectory t / q.scale.germe t) =
      (p.trajectory t / q.trajectory t) / (p.scale.div q.scale).germe t
    rw [Ponto.germe_div _ _ ht'.ne']
    field_simp [p.scale_ne ht',q.scale_ne ht',hq]

/-- The original operand and its scale stay present even when the
    scalar projection tends to zero. -/
theorem limit_zero (p : GermWithScale) (horder : 0 < p.scale.m) :
    Tendsto p.trajectory (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := p.normalized.mul (Ponto.estado_zero_tendsto p.scale horder)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_cancel₀ _ (p.scale_ne ht)

/-- Exact finite coefficient, with order zero, not a truncated scalar. -/
theorem limit_finite (p : GermWithScale) (horder : p.scale.m = 0) :
    Tendsto p.trajectory (𝓝[>] (0:ℝ)) (𝓝 p.scale.a) := by
  have hscale : Tendsto p.scale.germe (𝓝[>] (0:ℝ)) (𝓝 p.scale.a) := by
    have he : p.scale.germe = (fun _ : ℝ => p.scale.a) := by
      funext t
      simp [Ponto.germe,horder]
    rw [he]
    exact tendsto_const_nhds
  have h := p.normalized.mul hscale
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_cancel₀ _ (p.scale_ne ht)

/-- Sign is derived from the actual normalized trajectory. -/
theorem eventually_pos (p : GermWithScale) (ha : 0<p.scale.a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < p.trajectory t := by
  filter_upwards [self_mem_nhdsWithin,p.normalized_eventually_positive] with t ht h
  have ht' : 0<t := ht
  have hs : 0<p.scale.germe t := mul_pos ha (zpow_pos ht' _)
  exact (div_pos_iff_of_pos_right hs).mp h

theorem eventually_neg (p : GermWithScale) (ha : p.scale.a<0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), p.trajectory t < 0 := by
  filter_upwards [self_mem_nhdsWithin,p.normalized_eventually_positive] with t ht h
  have ht' : 0<t := ht
  have hs : p.scale.germe t<0 := mul_neg_of_neg_of_pos ha (zpow_pos ht' _)
  rcases div_pos_iff.mp h with ⟨_,hp⟩ | ⟨hn,_⟩
  · exact False.elim (not_lt_of_ge hp.le hs)
  · exact hn

/-- One-sided zero retains the sign of approach and does not assert
    equality to zero at any finite point. -/
theorem limit_positive_zero (p : GermWithScale) (hm : 0<p.scale.m) (ha : 0<p.scale.a) :
    Tendsto p.trajectory (𝓝[>] (0:ℝ)) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (p.limit_zero hm) (p.eventually_pos ha)

theorem limit_negative_zero (p : GermWithScale) (hm : 0<p.scale.m) (ha : p.scale.a<0) :
    Tendsto p.trajectory (𝓝[>] (0:ℝ)) (𝓝[<] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (p.limit_zero hm) (p.eventually_neg ha)

/-- Positive divergence follows from the actual scale and the normalized
    ratio; a positive coefficient is not interpreted as a guessed infinity. -/
theorem limit_positive_infinity (p : GermWithScale) (hm : p.scale.m<0) (ha : 0<p.scale.a) :
    Tendsto p.trajectory (𝓝[>] (0:ℝ)) atTop := by
  have hscale := (Ponto.estado_infinito_tendsto p.scale hm ha).const_mul_atTop (by norm_num : (0:ℝ)<1/2)
  apply tendsto_atTop_mono' _ _ hscale
  have hr := p.normalized.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))
  filter_upwards [self_mem_nhdsWithin,hr] with t ht h
  have ht' : 0<t := ht
  have hs : 0<p.scale.germe t := mul_pos ha (zpow_pos ht' _)
  exact le_of_lt ((lt_div_iff₀ hs).mp h)

/-- Cancellation of identical dominant scales: the residual's ratio is
    genuinely zero in the limit, but the residual itself need not vanish. -/
theorem equal_scale_cancellation (p q : GermWithScale) (h : p.scale = q.scale) :
    Tendsto (fun t => (p.trajectory t-q.trajectory t)/p.scale.germe t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hq := q.normalized
  rw [←h] at hq
  have hh := p.normalized.sub hq
  rw [sub_self] at hh
  simpa only [sub_div] using hh


/-- Negation preserves the trajectory and flips the coefficient,
    hence preserves order while reversing orientation. -/
noncomputable def neg (p : GermWithScale) : GermWithScale where
  trajectory := fun t => -p.trajectory t
  scale := ⟨-p.scale.a,p.scale.m,neg_ne_zero.mpr p.scale.a_ne⟩
  normalized := by
    refine p.normalized.congr' ?_
    filter_upwards with t
    simp only [Ponto.germe,neg_mul,neg_div_neg_eq]

theorem limit_negative_infinity (p : GermWithScale) (hm : p.scale.m<0)
    (ha : p.scale.a<0) : Tendsto p.trajectory (𝓝[>] (0:ℝ)) atBot := by
  have h := (p.neg).limit_positive_infinity hm (neg_pos.mpr ha)
  have hh := tendsto_neg_atTop_atBot.comp h
  simpa [Function.comp_def,neg] using hh

/-- Genuine dominant-order addition: higher order is negligible after
    normalization, but its original function is not erased. -/
noncomputable def addLowerOrder (p q : GermWithScale) (hm : p.scale.m < q.scale.m) :
    GermWithScale where
  trajectory := fun t => p.trajectory t+q.trajectory t
  scale := p.scale
  normalized := by
    have horder : 0 < (q.scale.div p.scale).m := by
      change 0 < q.scale.m-p.scale.m
      omega
    have hscale := Ponto.estado_zero_tendsto (q.scale.div p.scale) horder
    have hq := q.normalized.mul hscale
    rw [mul_zero] at hq
    have h := p.normalized.add hq
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    show p.trajectory t/p.scale.germe t +
      q.trajectory t/q.scale.germe t*(q.scale.div p.scale).germe t =
      (p.trajectory t+q.trajectory t)/p.scale.germe t
    rw [Ponto.germe_div _ _ ht'.ne']
    field_simp [p.scale_ne ht',q.scale_ne ht']

/-- Equal orders are resolved only when the coefficients do not cancel.
    Otherwise equal_scale_cancellation records a vanishing normalized
    residual without claiming an exact zero or inventing the next order. -/
noncomputable def addSameOrder (p q : GermWithScale) (hm : p.scale.m=q.scale.m)
    (hc : p.scale.a+q.scale.a ≠ 0) : GermWithScale where
  trajectory := fun t => p.trajectory t+q.trajectory t
  scale := ⟨p.scale.a+q.scale.a,p.scale.m,hc⟩
  normalized := by
    have h := ((p.normalized.const_mul p.scale.a).add
      (q.normalized.const_mul q.scale.a)).div_const (p.scale.a+q.scale.a)
    simp only [mul_one,div_self hc] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    have ht0 : t^p.scale.m ≠ 0 := zpow_ne_zero _ ht'.ne'
    show (p.scale.a*(p.trajectory t/p.scale.germe t)+
            q.scale.a*(q.trajectory t/q.scale.germe t))/(p.scale.a+q.scale.a) =
      (p.trajectory t+q.trajectory t)/((p.scale.a+q.scale.a)*t^p.scale.m)
    simp only [Ponto.germe,←hm]
    field_simp [p.scale.a_ne,q.scale.a_ne,hc,ht0]

#print axioms GermWithScale.neg
#print axioms GermWithScale.limit_negative_infinity
#print axioms GermWithScale.addLowerOrder
#print axioms GermWithScale.addSameOrder


/-- Tolerance is a certified eventual bound on the normalized error,
    not an assertion of exact equality. -/
theorem normalized_tolerance (p : GermWithScale) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), |p.trajectory t/p.scale.germe t-1|<ε := by
  have h := (Metric.tendsto_nhds.mp p.normalized) ε hε
  simpa only [Real.dist_eq] using h

/-- Exact eventual agreement is strictly a stronger requirement than
    merely having a dominant scale. -/
theorem normalized_exact_iff (p : GermWithScale) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), p.trajectory t/p.scale.germe t=1) ↔
      p.trajectory =ᶠ[𝓝[>] (0:ℝ)] p.scale.germe := by
  constructor
  · intro h
    filter_upwards [h,self_mem_nhdsWithin] with t ht ht0
    exact (div_eq_one_iff_eq (p.scale_ne ht0)).mp ht
  · intro h
    filter_upwards [h,self_mem_nhdsWithin] with t ht ht0
    rw [ht,div_self (p.scale_ne ht0)]

#print axioms GermWithScale.normalized_tolerance
#print axioms GermWithScale.normalized_exact_iff

end GermWithScale

/-- Original positive-base power operands, with their log-normalized
    trajectory. No scalar indeterminate is used as evidence. -/
structure LogPowerPath (α : Type*) (l : Filter α) where
  base : α → ℝ
  exponent : α → ℝ
  positive : ∀ᶠ t in l, 0<base t

namespace LogPowerPath
variable {α : Type*} {l : Filter α}
noncomputable def power (p : LogPowerPath α l) (t : α) : ℝ :=
  (p.base t) ^ (p.exponent t)
noncomputable def logScale (p : LogPowerPath α l) (t : α) : ℝ :=
  Real.log (p.base t)*p.exponent t

theorem power_log_eventually (p : LogPowerPath α l) :
    p.power =ᶠ[l] fun t => Real.exp (p.logScale t) := by
  filter_upwards [p.positive] with t ht
  exact Real.rpow_def_of_pos ht _

theorem resolve_finite (p : LogPowerPath α l) {c : ℝ}
    (h : Tendsto p.logScale l (𝓝 c)) : Tendsto p.power l (𝓝 (Real.exp c)) :=
  (Real.continuous_exp.continuousAt.tendsto.comp h).congr' p.power_log_eventually.symm

theorem resolve_positive_infinity (p : LogPowerPath α l)
    (h : Tendsto p.logScale l atTop) : Tendsto p.power l atTop :=
  (Real.tendsto_exp_atTop.comp h).congr' p.power_log_eventually.symm

theorem resolve_positive_zero (p : LogPowerPath α l)
    (h : Tendsto p.logScale l atBot) : Tendsto p.power l (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (Real.tendsto_exp_atBot.comp h).congr' p.power_log_eventually.symm
  · filter_upwards [p.positive] with t ht
    exact Real.rpow_pos_of_pos ht _

end LogPowerPath

#print axioms GermWithScale.mul
#print axioms GermWithScale.div
#print axioms GermWithScale.limit_zero
#print axioms GermWithScale.limit_finite
#print axioms GermWithScale.limit_positive_zero
#print axioms GermWithScale.limit_negative_zero
#print axioms GermWithScale.limit_positive_infinity
#print axioms GermWithScale.equal_scale_cancellation
#print axioms LogPowerPath.resolve_finite
#print axioms LogPowerPath.resolve_positive_infinity
#print axioms LogPowerPath.resolve_positive_zero


/-- A positive zero divided by positive infinity is determined and keeps
    its positive orientation. It is not one of the indeterminate forms. -/
theorem positive_zero_div_infinity {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l (𝓝[>] (0:ℝ))) (hg : Tendsto g l atTop) :
    Tendsto (fun t => f t/g t) l (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (hf.mono_right inf_le_left).div_atTop hg
  · filter_upwards [hf.eventually self_mem_nhdsWithin,hg.eventually_gt_atTop 0] with t hft hgt
    exact div_pos hft hgt

/-- The exact positive-base trajectory for the 1^∞ form: the finite
    resolved value depends on the retained log-rate c. -/
theorem one_pow_infinity_resolved (c : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (c*t)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] (0:ℝ)) atTop ∧
    Tendsto (fun t : ℝ => (Real.exp (c*t)) ^ (t⁻¹)) (𝓝[>] 0) (𝓝 (Real.exp c)) := by
  refine ⟨?_,tendsto_inv_nhdsGT_zero,?_⟩
  · have h : ContinuousAt (fun t : ℝ => Real.exp (c*t)) 0 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    simpa using (h.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => Real.exp (c*t)) (𝓝[>] 0) (𝓝 (Real.exp (c*0))))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := (show 0<t from ht).ne'
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    field_simp

/-- The ∞^0 form also retains the base, exponent and exact log-rate.
    All three limits are proved, not assigned by a scalar table. -/
theorem infinity_pow_zero_resolved (c : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] (0:ℝ)) atTop ∧
    Tendsto (fun t : ℝ => c / -Real.log t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ => (t⁻¹) ^ (c / -Real.log t)) (𝓝[>] 0) (𝓝 (Real.exp c)) := by
  refine ⟨tendsto_inv_nhdsGT_zero,?_,?_⟩
  · have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => -c) (𝓝[>] 0) (𝓝 (-c))).div_atBot
        Real.tendsto_log_nhdsGT_zero
    simpa [div_neg,neg_div] using h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    have hlog : Real.log t ≠ 0 := (Real.log_neg ht.1 ht.2).ne
    rw [Real.rpow_def_of_pos (inv_pos.mpr ht.1),Real.log_inv]
    congr 1
    field_simp

/-- The ∞−∞ form can yield any prescribed finite real residual even
    though both original trajectories diverge to positive infinity. -/
theorem infinity_sub_infinity_any_finite (c : ℝ) :
    Tendsto (fun t : ℝ => t+c) atTop atTop ∧
    Tendsto (fun t : ℝ => t) atTop atTop ∧
    Tendsto (fun t : ℝ => (t+c)-t) atTop (𝓝 c) := by
  refine ⟨tendsto_atTop_add_const_right atTop c tendsto_id,tendsto_id,?_⟩
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => c) atTop (𝓝 c))

#print axioms positive_zero_div_infinity
#print axioms one_pow_infinity_resolved
#print axioms infinity_pow_zero_resolved
#print axioms infinity_sub_infinity_any_finite


/-- The exact finite normalized interval retains both bounds; it does
    not conflate a nonzero tolerance with equality. -/
theorem GermWithScale.normalized_interval (p : GermWithScale) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      1-ε < p.trajectory t/p.scale.germe t ∧ p.trajectory t/p.scale.germe t < 1+ε := by
  filter_upwards [p.normalized_tolerance ε hε] with t ht
  have hh := abs_lt.mp ht
  constructor <;> linarith [hh.1,hh.2]

/-- True residual of the normalized trajectory, with its limiting proof.
    The value of this function is not required to be identically zero. -/
noncomputable def GermWithScale.normalizedResidual (p : GermWithScale) (t : ℝ) : ℝ :=
  p.trajectory t/p.scale.germe t-1

theorem GermWithScale.normalizedResidual_tendsto (p : GermWithScale) :
    Tendsto p.normalizedResidual (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := p.normalized.sub (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 1))
  change Tendsto (fun t => p.trajectory t/p.scale.germe t-1) (𝓝[>] (0:ℝ)) (𝓝 0)
  simpa using h

/-- The zero-times-infinity form realizes every positive finite value:
    both operand limits and the result are separate checked statements. -/
theorem zero_mul_infinity_positive_value (c : ℝ) (hc : 0<c) :
    Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝[>] 0) ∧
    Tendsto (fun t : ℝ => c/t) (𝓝[>] (0:ℝ)) atTop ∧
    Tendsto (fun t : ℝ => t*(c/t)) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  refine ⟨tendsto_id,?_,?_⟩
  · simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := (show 0<t from ht).ne'
    field_simp

#print axioms GermWithScale.normalized_interval
#print axioms GermWithScale.normalizedResidual_tendsto
#print axioms zero_mul_infinity_positive_value

end ATK.Indeterminacy

#print axioms ATK.Indeterminacy.Ponto.germe_mul
#print axioms ATK.Indeterminacy.Ponto.germe_div
#print axioms ATK.Indeterminacy.Ponto.germe_inv
#print axioms ATK.Indeterminacy.Ponto.mul_inv_eq_um
#print axioms ATK.Indeterminacy.Ponto.estado_div_zero_iff
#print axioms ATK.Indeterminacy.Ponto.estado_div_finito_iff
#print axioms ATK.Indeterminacy.Ponto.estado_div_infinito_iff
#print axioms ATK.Indeterminacy.Ponto.estadoOrdem_zero_iff
#print axioms ATK.Indeterminacy.Ponto.estadoOrdem_finito_iff
#print axioms ATK.Indeterminacy.Ponto.estadoOrdem_infinito_iff
#print axioms ATK.Indeterminacy.Ponto.estado_inv_infinito_iff
#print axioms ATK.Indeterminacy.Ponto.estado_inv_zero_iff
#print axioms ATK.Indeterminacy.Ponto.estado_inv_finito_iff
#print axioms ATK.Indeterminacy.Ponto.medida_finita
#print axioms ATK.Indeterminacy.Ponto.estado_zero_tendsto
#print axioms ATK.Indeterminacy.Ponto.estado_infinito_tendsto
#print axioms ATK.Indeterminacy.zero_div_zero_tres_estados
#print axioms ATK.Indeterminacy.inf_div_inf_tres_estados
#print axioms ATK.Indeterminacy.zero_div_zero_qualquer_valor
#print axioms ATK.Indeterminacy.limite_perde_ordem
#print axioms ATK.Indeterminacy.lhopital_mede
#print axioms ATK.Indeterminacy.exp_sub_one_div_mede
#print axioms ATK.Indeterminacy.zero_pow_zero_mede
#print axioms ATK.Indeterminacy.zero_pow_zero_tendsto
#print axioms ATK.Indeterminacy.zero_divI_zero
#print axioms ATK.Indeterminacy.divI_of_ne
#print axioms ATK.Indeterminacy.ι_injective
#print axioms ATK.Indeterminacy.I_ne_ι
#print axioms ATK.Indeterminacy.ι_add
#print axioms ATK.Indeterminacy.ι_mul
#print axioms ATK.Indeterminacy.mulI_I
#print axioms ATK.Indeterminacy.addI_I
#print axioms ATK.Indeterminacy.sem_cancelamento
#print axioms ATK.Indeterminacy.nao_anel
#print axioms ATK.Indeterminacy.RH_I_iff
#print axioms ATK.Indeterminacy.Quatro.nao_B
#print axioms ATK.Indeterminacy.Quatro.nao_N
#print axioms ATK.Indeterminacy.Quatro.nao_T
#print axioms ATK.Indeterminacy.Quatro.nao_nao
#print axioms ATK.Indeterminacy.Quatro.junta_comm
#print axioms ATK.Indeterminacy.Quatro.junta_assoc
#print axioms ATK.Indeterminacy.Quatro.junta_idem
#print axioms ATK.Indeterminacy.Quatro.nao_explode
#print axioms ATK.Indeterminacy.closedMath_iff
#print axioms ATK.Indeterminacy.closed_e_refutado_impossivel
#print axioms ATK.Indeterminacy.flag_nao_e_prova
#print axioms ATK.Indeterminacy.um_gerador_quadrado
#print axioms ATK.Indeterminacy.um_gerador_otimo
#print axioms ATK.Indeterminacy.log_majorante_tendsto
#print axioms ATK.Indeterminacy.monotona_nao_basta

#print axioms ATK.Indeterminacy.exactValueEquivOption

#print axioms ATK.Indeterminacy.divI_legacy
#print axioms ATK.Indeterminacy.addI_legacy
#print axioms ATK.Indeterminacy.mulI_legacy


/-! Compatibility-preserving recovery from the earlier experimental branch. Historical zero tags do not manufacture witnesses. -/
namespace ATK.Indeterminacy
section OrderedExtension
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Positive infinitesimal relative to the embedded natural numbers. -/
def PositiveInfinitesimal (e : K) : Prop :=
  0 < e ∧ ∀ n : ℕ, (n : K) * e < 1

/-- Positive unlimited element. -/
def PositiveUnlimited (h : K) : Prop :=
  0 < h ∧ ∀ n : ℕ, (n : K) < h

theorem infinitesimal_inverse_iff (e : K) (he : 0 < e) :
    PositiveInfinitesimal e ↔ PositiveUnlimited e⁻¹ := by
  constructor
  · intro h
    refine ⟨inv_pos.mpr he, fun n => ?_⟩
    rw [← one_div]
    exact (lt_div_iff₀ he).2 (h.2 n)
  · intro h
    refine ⟨he, fun n => ?_⟩
    have hn := h.2 n
    rw [← one_div] at hn
    exact (lt_div_iff₀ he).1 hn

theorem infinitesimal_inverse_product (e : K) (he : PositiveInfinitesimal e) :
    e * e⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt he.1)

end OrderedExtension
end ATK.Indeterminacy
#print axioms ATK.Indeterminacy.infinitesimal_inverse_iff
#print axioms ATK.Indeterminacy.infinitesimal_inverse_product


namespace ATK.Indeterminacy
section SignedExtension
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def NegativeInfinitesimal (e : K) : Prop := PositiveInfinitesimal (-e)
def NegativeUnlimited (h : K) : Prop := PositiveUnlimited (-h)

theorem negative_infinitesimal_inverse_iff (e : K) (he : e < 0) :
    NegativeInfinitesimal e ↔ NegativeUnlimited e⁻¹ := by
  unfold NegativeInfinitesimal NegativeUnlimited
  simpa only [inv_neg] using
    (infinitesimal_inverse_iff (-e) (neg_pos.mpr he))

theorem signed_infinitesimal_disjoint (e : K) :
    ¬ (PositiveInfinitesimal e ∧ NegativeInfinitesimal e) := by
  rintro ⟨hp, hn⟩
  exact (not_lt_of_ge (neg_nonpos.mpr (le_of_lt hp.1))) hn.1

theorem negative_infinitesimal_nonzero (e : K) (he : NegativeInfinitesimal e) :
    e ≠ 0 := by
  intro h
  have hp := he.1
  rw [h, neg_zero] at hp
  exact (lt_irrefl 0) hp

end SignedExtension
end ATK.Indeterminacy
#print axioms ATK.Indeterminacy.negative_infinitesimal_inverse_iff
#print axioms ATK.Indeterminacy.signed_infinitesimal_disjoint
#print axioms ATK.Indeterminacy.negative_infinitesimal_nonzero


namespace ATK.Indeterminacy
section InfinitesimalArithmetic
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem infinitesimal_lt_one {e : K} (he : PositiveInfinitesimal e) :
    e < 1 := by
  simpa using he.2 1

theorem infinitesimal_mul {e f : K}
    (he : PositiveInfinitesimal e) (hf : PositiveInfinitesimal f) :
    PositiveInfinitesimal (e * f) := by
  refine ⟨mul_pos he.1 hf.1, fun n => ?_⟩
  rw [← mul_assoc]
  calc
    (n : K) * e * f < 1 * f := mul_lt_mul_of_pos_right (he.2 n) hf.1
    _ < 1 := by simpa using infinitesimal_lt_one hf

theorem infinitesimal_mul_strict {e f : K}
    (he : PositiveInfinitesimal e) (hf : PositiveInfinitesimal f) :
    e * f < e ∧ e * f < f := by
  constructor
  · simpa using mul_lt_mul_of_pos_left (infinitesimal_lt_one hf) he.1
  · simpa using mul_lt_mul_of_pos_right (infinitesimal_lt_one he) hf.1

theorem infinitesimal_pow_succ {e : K} (he : PositiveInfinitesimal e) (n : ℕ) :
    PositiveInfinitesimal (e ^ (n + 1)) := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [pow_succ]
    exact infinitesimal_mul ih he

end InfinitesimalArithmetic
end ATK.Indeterminacy
#print axioms ATK.Indeterminacy.infinitesimal_mul
#print axioms ATK.Indeterminacy.infinitesimal_mul_strict
#print axioms ATK.Indeterminacy.infinitesimal_pow_succ
