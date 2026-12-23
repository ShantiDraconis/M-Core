import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ATK.UnifiedPolarity

/-!
# ATK — Estados de fechamento com `CONVERGING`, unificação prova/refutação e fronteira

Decisões do titular (21/12/2026):

* as obrigações passam a ser tratadas por **convergência**, sem exigir que a solução já
  tenha sido formulada pela comunidade;
* vale a convergência **provada** (`Tendsto` aceito pelo kernel) e a convergência
  **observada**, registrada no estado novo `CONVERGING`, que **nunca fecha**;
* prova e refutação de cada obrigação vivem numa **mesma estrutura**; o certificado
  final usa o formato de **fronteira**: `∀ θ, (θ ∈ R → P θ) ∧ (θ ∉ R → ¬ P θ)`;
* a camada de quatro valores (FDE: (0,0), (1,0), (0,1), (1,1)) estuda o estado "ambos"
  sem explosão, e **nunca** é transportada para o fechamento clássico (lei de Exclusividade).

Guarda central contra fechamento vazio: em Lean clássico, `P ∨ ¬ P`, `PSum P (¬ P)`,
`Σ b : Bool, if b then P else ¬ P` e `ATK.ClosureLinks.Outcome P` são **habitados para toda `P`**
(`outcome_trivial_classically`, `classicalSide_closes`). A auditoria de axiomas não separa
esse caso, porque `Classical.choice` aparece em quase toda a Mathlib. Por isso o lado
(`Side`) de cada obrigação tem de ser **um literal que o kernel reduz** (`rfl`/`decide`); um
lado escolhido por `Classical.em` não reduz e é rejeitado pelo teste do arquivo terminal.
-/

open Filter Topology

namespace ATK.ConvergenceLedger

/-! ## 1. Estados (sem NULL) -/

/-- Estados do fechamento. `CONVERGING` é o estado novo de 21/12/2026. -/
inductive ObState where
  | OPEN_MATH
  | PARAMETER_UNRESOLVED
  | WITNESS_REQUIRED
  | PROOF_REQUIRED
  | VERIFICATION_REQUIRED
  | REFUTED
  | VERIFIED
  | CLOSED_MATH
  | CONVERGING
  /-- Fechamento na camada FDE (decisão do titular, 21/12/2026). Não é `CLOSED_MATH`:
  ver `ATK.FDEClosure.closed_fde_nao_decide`. -/
  | CLOSED_FDE
  /-- Verificado **fora** do kernel do ATK por um certificado externo registrado (decisão do titular,
  23/12/2026: só `FermatLastTheorem`, certificado da Anthropic de 04/09/2026, Mathlib v4.33.0).
  Não é `CLOSED_MATH` nem `VERIFIED`: não carrega prova no kernel (`Evidence` = `PUnit`). -/
  | VERIFIED_EXTERNAL
  deriving DecidableEq, Repr

/-- Lado de um fechamento. -/
inductive Side where
  | prova
  | refutacao
  deriving DecidableEq, Repr

/-- O que cada lado fecha. -/
def Closed (P : Prop) : Side → Prop
  | .prova => P
  | .refutacao => ¬ P

theorem closed_prova (P : Prop) : Closed P .prova ↔ P := Iff.rfl

theorem closed_refutacao (P : Prop) : Closed P .refutacao ↔ ¬ P := Iff.rfl

/-- **Lei de Exclusividade**: os dois lados nunca fecham juntos no kernel clássico. -/
theorem exclusividade (P : Prop) (hp : Closed P .prova) (hr : Closed P .refutacao) : False :=
  hr hp

/-! ## 2. Guarda contra o fechamento por `Classical.em` -/

open ATK.ClosureLinks (Outcome TerminalWitness)

/-- O lado de um `Outcome` (estrutura já existente em `ATK.ClosureLinks`). -/
def outcomeSide {P : Prop} : Outcome P → Side
  | .proved _ => .prova
  | .refuted _ => .refutacao

theorem outcome_closed {P : Prop} : (r : Outcome P) → Closed P (outcomeSide r)
  | .proved h => h
  | .refuted h => h

/-- `Outcome P` → `PSum P (¬ P)`. -/
def outcomeToPSum {P : Prop} : Outcome P → PSum P (¬ P)
  | .proved h => .inl h
  | .refuted h => .inr h

/-- **Guarda**: `Classical.em` fabrica um `Outcome` para QUALQUER proposição.
Logo, `Outcome P` (ou `PSum P (¬ P)`) sozinho não é fechamento. -/
theorem outcome_trivial_classically (P : Prop) : Nonempty (Outcome P) := by
  rcases Classical.em P with h | h
  · exact ⟨.proved h⟩
  · exact ⟨.refuted h⟩

open Classical in
/-- O lado "escolhido" por `Classical.em`. Não reduz no kernel. -/
noncomputable def classicalSide (P : Prop) : Side := if P then .prova else .refutacao

/-- **Guarda**: com o lado clássico, toda proposição "fecha". É exatamente isto que o
arquivo terminal proíbe, exigindo lados que reduzem por `rfl`. -/
theorem classicalSide_closes (P : Prop) : Closed P (classicalSide P) := by
  unfold classicalSide
  split_ifs with h
  · exact h
  · exact h

/-! ## 3. Registro por obrigação: evidência indexada pelo estado -/

/-- Convergência **observada** (fora do kernel): dados racionais, janela verificada e
histórico. Nada aqui é prova. -/
structure ConvergenceRecord where
  /-- nome Lean da sequência `a(N)` -/
  sequence : String
  /-- alvo do `Tendsto` -/
  target : String
  /-- maior `N` calculado -/
  verifiedUpTo : ℕ
  /-- menor valor observado na janela final -/
  lower : ℚ
  /-- maior valor observado na janela final -/
  upper : ℚ
  /-- execuções: data, fonte, SHA -/
  history : List String
  /-- lado para o qual a evidência aponta (`none` = neutro) -/
  pointsTo : Option Side

/-- O que cada estado carrega. Só `CLOSED_MATH`/`VERIFIED` carregam `P`; só `REFUTED`
carrega `¬ P`; `CONVERGING` carrega dados observados. -/
def Evidence (P : Prop) : ObState → Type
  | .CLOSED_MATH => PLift P
  | .VERIFIED => PLift P
  | .REFUTED => PLift (¬ P)
  | .CONVERGING => ConvergenceRecord
  | _ => PUnit

/-- Registro de uma obrigação. -/
structure Ledger (P : Prop) where
  state : ObState
  evidence : Evidence P state

/-- Correção: `CLOSED_MATH`/`VERIFIED` entregam `P`. -/
theorem Ledger.sound {P : Prop} (l : Ledger P)
    (h : l.state = .CLOSED_MATH ∨ l.state = .VERIFIED) : P := by
  rcases l with ⟨s, e⟩
  cases s <;> simp at h <;> exact PLift.down e

/-- Correção: `REFUTED` entrega `¬ P`. -/
theorem Ledger.refuted {P : Prop} (l : Ledger P) (h : l.state = .REFUTED) : ¬ P := by
  rcases l with ⟨s, e⟩
  cases s <;> simp at h <;> exact PLift.down e

/-- Registro vazio, usado só como testemunha da garantia abaixo. -/
def emptyRecord : ConvergenceRecord := ⟨"", "", 0, 0, 0, [], none⟩

/-- Um registro `CONVERGING` para a proposição `False`. -/
def convergingFalse : Ledger False := ⟨.CONVERGING, emptyRecord⟩

/-- **Garantia de tipo**: `CONVERGING` nunca implica `VERIFIED`/`CLOSED_MATH`. Existe registro
`CONVERGING` até para `False`, e nenhum registro de `False` está em `CLOSED_MATH`/`VERIFIED`. -/
theorem converging_never_closes :
    convergingFalse.state = .CONVERGING ∧
      ∀ l : Ledger False, ¬ (l.state = .CLOSED_MATH ∨ l.state = .VERIFIED) :=
  ⟨rfl, fun l h => l.sound h⟩

/-- A única saída de `CONVERGING` para `CLOSED_MATH` é com um termo de `P`. -/
def Ledger.promote {P : Prop} (_ : Ledger P) (h : P) : Ledger P :=
  ⟨.CLOSED_MATH, (PLift.up h : PLift P)⟩

/-- A única saída de `CONVERGING` para `REFUTED` é com um termo de `¬ P`. -/
def Ledger.refute {P : Prop} (_ : Ledger P) (h : ¬ P) : Ledger P :=
  ⟨.REFUTED, (PLift.up h : PLift (¬ P))⟩

/-! ## 4. Rota unificada por convergência (prova e refutação numa estrutura) -/

/-- Uma sequência, o limite provado no kernel, o ponto exato `t` e as duas pontes.
A obrigação fica reduzida a decidir o valor do limite: `L = t` fecha a prova,
`L ≠ t` fecha a refutação. -/
structure UnifiedRoute (P : Prop) where
  a : ℕ → ℝ
  L : ℝ
  t : ℝ
  conv : Tendsto a atTop (𝓝 L)
  provaBridge : L = t → P
  refutacaoBridge : L ≠ t → ¬ P

namespace UnifiedRoute

variable {P : Prop} (R : UnifiedRoute P)

/-- Prova e refutação juntas: `P ⟺ L = t`. -/
theorem iff_exact : P ↔ R.L = R.t :=
  ⟨fun hP => by
    by_contra hne
    exact R.refutacaoBridge hne hP, R.provaBridge⟩

/-- `¬ P ⟺ L ≠ t`. -/
theorem not_iff_exact : ¬ P ↔ R.L ≠ R.t := not_congr R.iff_exact

/-- Lado prova por compressão: `t ≤ a N ≤ u N` com `u N → t`. -/
theorem prova_of_squeeze (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 R.t))
    (hlo : ∀ n, R.t ≤ R.a n) (hup : ∀ n, R.a n ≤ u n) : P :=
  R.provaBridge (tendsto_nhds_unique R.conv
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu hlo hup))

/-- Lado refutação por margem uniforme: `a N ≥ t + ε` com `ε > 0`. -/
theorem refutacao_of_gap (ε : ℝ) (hε : 0 < ε) (hgap : ∀ n, R.t + ε ≤ R.a n) : ¬ P := by
  apply R.refutacaoBridge
  have hL : R.t + ε ≤ R.L := ge_of_tendsto' R.conv hgap
  intro h
  linarith

end UnifiedRoute

/-! ## 5. Rota Π¹: refutação = testemunha finita -/

/-- `P ⟺ ∀ B, Q B` com `Q` antítona em `B` (caixas de busca crescentes). -/
structure PiOneRoute (P : Prop) where
  Q : ℕ → Prop
  anti : ∀ {m n : ℕ}, m ≤ n → Q n → Q m
  equiv : P ↔ ∀ B, Q B

namespace PiOneRoute

variable {P : Prop} (R : PiOneRoute P)

/-- Uma caixa com contraexemplo refuta. -/
theorem refutacao_of_witness (B : ℕ) (h : ¬ R.Q B) : ¬ P :=
  fun hP => h (R.equiv.mp hP B)

open Classical in
/-- Indicador da caixa `B`. -/
noncomputable def ind (B : ℕ) : ℝ := if R.Q B then 1 else 0

open Classical in
/-- **Convergência provada** do indicador: o limite é `1` se `P`, `0` se `¬ P`. -/
theorem ind_tendsto : Tendsto R.ind atTop (𝓝 (if P then (1 : ℝ) else 0)) := by
  by_cases hP : P
  · have h1 : R.ind = fun _ => (1 : ℝ) := funext fun B => by simp [ind, R.equiv.mp hP B]
    rw [h1, if_pos hP]
    exact tendsto_const_nhds
  · obtain ⟨B₀, hB₀⟩ : ∃ B, ¬ R.Q B := by
      by_contra h
      push_neg at h
      exact hP (R.equiv.mpr h)
    rw [if_neg hP]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop B₀] with n hn
    have hq : ¬ R.Q n := fun hq => hB₀ (R.anti hn hq)
    simp [ind, hq]

end PiOneRoute

/-! ## 6. Fronteira: prova e refutação no mesmo enunciado -/

/-- Formato de fronteira do certificado final: `P θ` dentro de `R`, `¬ P θ` fora. -/
structure Frontier {Θ : Type*} (P : Θ → Prop) where
  R : Set Θ
  inside : ∀ θ ∈ R, P θ
  outside : ∀ θ ∉ R, ¬ P θ

/-- A fronteira caracteriza `P` exatamente. -/
theorem Frontier.iff {Θ : Type*} {P : Θ → Prop} (F : Frontier P) (θ : Θ) : P θ ↔ θ ∈ F.R :=
  ⟨fun h => by
    by_contra hθ
    exact F.outside θ hθ h, F.inside θ⟩

/-- Com a pertinência decidível, cada `θ` recebe um lado **computável** (literal após `decide`). -/
def Frontier.side {Θ : Type*} {P : Θ → Prop} (F : Frontier P) [DecidablePred (· ∈ F.R)]
    (θ : Θ) : Side :=
  if θ ∈ F.R then .prova else .refutacao

theorem Frontier.side_closed {Θ : Type*} {P : Θ → Prop} (F : Frontier P)
    [DecidablePred (· ∈ F.R)] (θ : Θ) : Closed (P θ) (F.side θ) := by
  unfold Frontier.side
  split_ifs with h
  · exact F.inside θ h
  · exact F.outside θ h

/-! ## 7. Camada FDE (Belnap–Dunn): quatro valores sem explosão -/

/-- Valor de quatro estados: `t` = evidência positiva, `f` = evidência negativa.
(0,0) indeterminado, (1,0) prova, (0,1) refutação, (1,1) ambos. -/
structure V4 where
  t : Bool
  f : Bool
  deriving DecidableEq, Repr

/-- Fórmulas da linguagem do M-Core (imersão profunda). -/
inductive Fml where
  | atom : ℕ → Fml
  | neg : Fml → Fml
  | conj : Fml → Fml → Fml
  | disj : Fml → Fml → Fml
  deriving DecidableEq, Repr

/-- Semântica FDE. -/
def eval (v : ℕ → V4) : Fml → V4
  | .atom i => v i
  | .neg φ => ⟨(eval v φ).f, (eval v φ).t⟩
  | .conj φ ψ => ⟨(eval v φ).t && (eval v ψ).t, (eval v φ).f || (eval v ψ).f⟩
  | .disj φ ψ => ⟨(eval v φ).t || (eval v ψ).t, (eval v φ).f && (eval v ψ).f⟩

/-- Consequência FDE: preserva o valor designado (`t = true`). -/
def Entails (Γ : List Fml) (φ : Fml) : Prop :=
  ∀ v : ℕ → V4, (∀ ψ ∈ Γ, (eval v ψ).t = true) → (eval v φ).t = true

/-- Valoração de contraexemplo: átomo 0 em (1,1), demais em (0,0). -/
def vBoth : ℕ → V4 := fun i => if i = 0 then ⟨true, true⟩ else ⟨false, false⟩

/-- **Não-explosão**: `{p, ¬p}` não acarreta `q` em FDE. -/
theorem no_explosion : ¬ Entails [.atom 0, .neg (.atom 0)] (.atom 1) := by
  intro h
  have hq := h vBoth (by
    intro ψ hψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl <;> rfl)
  exact absurd hq (by decide)

/-- Teoria terminal FDE a partir dos ramos **certificados** de cada obrigação. -/
def terminalTheory (n : ℕ) (prova refut : ℕ → Bool) : List Fml :=
  (List.range n).flatMap fun i =>
    (if prova i then [Fml.atom i] else []) ++ (if refut i then [Fml.neg (.atom i)] else [])

/-- Valoração induzida pelos ramos certificados. -/
def certValuation (prova refut : ℕ → Bool) : ℕ → V4 := fun i => ⟨prova i, refut i⟩

/-- **Não-trivialidade da teoria terminal**: qualquer que seja o conjunto de ramos
certificados (inclusive com os dois lados de uma mesma obrigação), a teoria terminal FDE
não acarreta um átomo fora do índice. -/
theorem terminal_nontrivial (n : ℕ) (prova refut : ℕ → Bool) :
    ¬ Entails (terminalTheory n prova refut) (.atom n) := by
  intro h
  let v : ℕ → V4 := fun i => if i < n then ⟨true, true⟩ else ⟨false, false⟩
  have hv := h v (by
    intro ψ hψ
    simp only [terminalTheory, List.mem_flatMap, List.mem_range, List.mem_append] at hψ
    obtain ⟨i, hi, hψ⟩ := hψ
    rcases hψ with hψ | hψ
    · split_ifs at hψ with hp
      · simp only [List.mem_singleton] at hψ
        subst hψ
        simp [eval, v, hi]
      · simp at hψ
    · split_ifs at hψ with hr
      · simp only [List.mem_singleton] at hψ
        subst hψ
        simp [eval, v, hi]
      · simp at hψ)
  simp [eval, v] at hv

/-! ## 8. FINAL_ROOT com lado: VERIFIED_INDEX exige o certificado de cada obrigação -/

/-- Especificação com o lado de cada obrigação fixado **antes** da evidência. -/
structure SidedSpec where
  Obligation : Type
  statement : Obligation → Prop
  side : Obligation → Side

/-- Índice universal (mesma forma de `MCore.GlobalVerification.UniversalIndex`). -/
structure SidedIndex (S : SidedSpec) where
  covered : S.Obligation → Prop
  dependency : S.Obligation → S.Obligation → Prop

/-- `VERIFIED_INDEX` com certificado de lado: cobertura, boa fundação e, para cada
obrigação, o fechamento do lado fixado na especificação. -/
def VERIFIED_INDEX {S : SidedSpec} (I : SidedIndex S) : Prop :=
  (∀ p, I.covered p) ∧ WellFounded I.dependency ∧ ∀ p, Closed (S.statement p) (S.side p)

/-- `FINAL_ROOT(S) := Σ I : UniversalIndex S, VERIFIED_INDEX I`. -/
def FINAL_ROOT (S : SidedSpec) : Type :=
  { I : SidedIndex S // VERIFIED_INDEX I }

theorem final_root_sound {S : SidedSpec} (w : FINAL_ROOT S) (p : S.Obligation) :
    Closed (S.statement p) (S.side p) :=
  w.2.2.2 p

/-- **Correspondência**: há testemunha `w : FINAL_ROOT S` exatamente quando cada obrigação
tem o seu lado fechado. -/
theorem final_root_nonempty_iff (S : SidedSpec) :
    Nonempty (FINAL_ROOT S) ↔ ∀ p, Closed (S.statement p) (S.side p) := by
  constructor
  · rintro ⟨w⟩
    exact final_root_sound w
  · intro h
    refine ⟨⟨⟨fun _ => True, fun _ _ => False⟩, fun _ => trivial, ?_, h⟩⟩
    exact ⟨fun a => Acc.intro a fun _ hb => False.elim hb⟩

/-- **Guarda**: se o lado viesse de `Classical.em`, todo `FINAL_ROOT` seria habitado,
qualquer que fosse o enunciado. -/
noncomputable def classicalSpec (O : Type) (P : O → Prop) : SidedSpec :=
  ⟨O, P, fun o => classicalSide (P o)⟩

theorem classical_spec_trivial (O : Type) (P : O → Prop) :
    Nonempty (FINAL_ROOT (classicalSpec O P)) :=
  (final_root_nonempty_iff _).mpr fun o => classicalSide_closes (P o)

/-! ## 9. `w₇ : ∏ᵢ (Pᵢ ⊔ ¬Pᵢ)` e a correspondência com `VERIFIED_INDEX` -/

/-- Certificado terminal das sete linhas: lado literal + fechamento de cada lado. -/
structure TerminalCertificate (P : Fin 7 → Prop) where
  side : Fin 7 → Side
  closed : ∀ i, Closed (P i) (side i)

/-- `w₇ : ∏ᵢ (Pᵢ ⊔ ¬Pᵢ)` é `ATK.ClosureLinks.TerminalWitness` (já existente). -/
abbrev W7 (P : Fin 7 → Prop) : Type := TerminalWitness P

def TerminalCertificate.toW7 {P : Fin 7 → Prop} (c : TerminalCertificate P) : W7 P := fun i =>
  match c.side i, c.closed i with
  | .prova, h => .proved h
  | .refutacao, h => .refuted h

/-- Especificação de sete linhas com os lados do certificado. -/
def sevenSpec (P : Fin 7 → Prop) (side : Fin 7 → Side) : SidedSpec := ⟨Fin 7, P, side⟩

/-- **Correspondência** entre as sete testemunhas e `VERIFIED_INDEX`. -/
def TerminalCertificate.toFinalRoot {P : Fin 7 → Prop} (c : TerminalCertificate P) :
    FINAL_ROOT (sevenSpec P c.side) :=
  ⟨⟨fun _ => True, fun _ _ => False⟩, fun _ => trivial,
    ⟨fun a => Acc.intro a fun _ hb => False.elim hb⟩, c.closed⟩

/-- **Guarda**: `W7 P` é habitado classicamente para QUALQUER `P`; logo `w₇` só conta com
lados literais (ver `TerminalCertificate` e o teste do arquivo terminal). -/
theorem w7_trivial_classically (P : Fin 7 → Prop) : Nonempty (W7 P) :=
  ⟨fun i => Classical.choice (outcome_trivial_classically (P i))⟩

end ATK.ConvergenceLedger
