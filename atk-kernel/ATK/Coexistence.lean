import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Data.Set.Card
import ATK.FinalCertificate
import ATK.ConflictResolution

/-!
# ATK — Operador de conflito, lei de coexistência e `FINAL_ROOT_MATH`

Decisões do titular (21/12/2026):

* o **conflito** `(A → P) ∧ (B → ¬P)` é produtor de teoremas: dá `¬(A ∧ B)`
  (`ATK.ConflictResolution.conflict_theorem`, já na main, commit c5fa8cb). Aqui ficam as leis
  por cima dele: simetria, transferência, composição, redução residual e fronteira;
* **coexistência = prova + refutação**: o objeto unificado `𝒯 = (C, D⁺, D⁻, R)` preserva os dois
  desenvolvimentos sobre uma estrutura comum (`UnifiedTheorem`, na forma proposta pelo titular);
* `FINAL_ROOT_MATH := ∏ᵢ (D⁺ᵢ ⊕ D⁻ᵢ)`, genérico sobre qualquer família `P : ι → Prop`, com os
  sete problemas como primeira instância. `FINAL_ROOT` (Σ I, VERIFIED_INDEX I) continua com o
  mesmo nome, como estrutura de validade.

O que é e o que não é:

* `FINAL_ROOT_MATH` é habitável **sem inconsistência**, porque `D⁺` e `D⁻` são derivações
  contextualizadas (`C ∧ H⁺ → P`, `C ∧ H⁻ → ¬P`); a relação `R` exige o mesmo contexto `C`, e
  então `¬(H⁺ ∧ H⁻)` sai como teorema (`UnifiedTheorem.residuo_incompativel`).
* Habitar `FINAL_ROOT_MATH` **não resolve** os enunciados clássicos. A passagem para
  `FINAL_ROOT` exige decidir, com lado literal, qual das hipóteses residuais vale
  (`math_to_classical`). A correspondência `FINAL_ROOT_MATH ↔ FINAL_ROOT` fica registrada como
  **obrigação** (`Correspondencia`), não como teorema.
* As hipóteses `H⁺ᵢ`, `H⁻ᵢ` têm de ser fixadas na especificação: com hipóteses livres, `False`
  serve para as duas e o objeto é vazio de conteúdo (`math_vacuo_sem_especificacao`).
-/

open ATK.ConvergenceLedger ATK.ConflictResolution

namespace ATK.Coexistence

/-! ## 1. Operador de conflito e suas leis -/

/-- Conflito sobre a mesma `P`: uma derivação de `P` sob `H₁`, uma de `¬P` sob `H₂`. -/
structure Conflict (P : Prop) where
  H₁ : Prop
  H₂ : Prop
  dP : H₁ → P
  dR : H₂ → ¬ P

namespace Conflict

variable {P Q : Prop}

/-- O teorema que o conflito produz: `¬(H₁ ∧ H₂)`. -/
theorem incompat (c : Conflict P) : ¬ (c.H₁ ∧ c.H₂) := conflict_theorem c.dP c.dR

/-- `H₁` exclui `H₂`. -/
theorem exclui_neg (c : Conflict P) (h : c.H₁) : ¬ c.H₂ :=
  positive_excludes_negative_context c.dP c.dR h

/-- `H₂` exclui `H₁`. -/
theorem exclui_pos (c : Conflict P) (h : c.H₂) : ¬ c.H₁ :=
  negative_excludes_positive_context c.dP c.dR h

/-- **Simetria**: conflito sobre `P` é conflito sobre `¬P`, com os papéis trocados. -/
def symm (c : Conflict P) : Conflict (¬ P) :=
  ⟨c.H₂, c.H₁, c.dR, fun h hn => hn (c.dP h)⟩

/-- **Transferência por implicação**: hipóteses mais fortes herdam o conflito. -/
def strengthen (c : Conflict P) {H₁' H₂' : Prop} (f : H₁' → c.H₁) (g : H₂' → c.H₂) :
    Conflict P :=
  ⟨H₁', H₂', fun h => c.dP (f h), fun h => c.dR (g h)⟩

/-- **Transferência por equivalência** do alvo. -/
def transfer (c : Conflict P) (h : P ↔ Q) : Conflict Q :=
  ⟨c.H₁, c.H₂, fun x => h.mp (c.dP x), fun x q => c.dR x (h.mpr q)⟩

/-- **Composição**: conflitos sobre `P` e `Q` dão conflito sobre `P ∧ Q`. -/
def and (c : Conflict P) (d : Conflict Q) : Conflict (P ∧ Q) :=
  ⟨c.H₁ ∧ d.H₁, c.H₂ ∨ d.H₂, fun h => ⟨c.dP h.1, d.dP h.2⟩,
    fun h hpq => h.elim (fun h₂ => c.dR h₂ hpq.1) (fun h₂ => d.dR h₂ hpq.2)⟩

/-- **Detector de inconsistência**: se as duas hipóteses forem incondicionais, a base clássica
é inconsistente. Isto nunca é fechamento de `P`. -/
theorem inconsistencia (c : Conflict P) (h₁ : c.H₁) (h₂ : c.H₂) : False :=
  c.incompat ⟨h₁, h₂⟩

end Conflict

/-- **Redução residual** com contexto comum (`shared_context_residual`). -/
theorem reducao_residual {C R S P : Prop} (pos : C ∧ R → P) (neg : C ∧ S → ¬ P) (common : C) :
    ¬ (R ∧ S) :=
  shared_context_residual pos neg common

/-- **Fronteira de um conflito parametrizado**: as regiões de prova e de refutação são
disjuntas. -/
theorem regioes_disjuntas {Θ : Type*} {P A B : Θ → Prop}
    (dP : ∀ θ, A θ → P θ) (dR : ∀ θ, B θ → ¬ P θ) :
    {θ | A θ} ∩ {θ | B θ} = ∅ := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  exact fun h => dR θ h.2 (dP θ h.1)

/-- Resíduo de um conflito parametrizado: onde nenhuma das duas hipóteses vale. É a nova
obrigação que o conflito produz. -/
def residuo {Θ : Type*} (A B : Θ → Prop) : Set Θ := {θ | ¬ A θ ∧ ¬ B θ}

/-- Resíduo vazio ⇒ fronteira exata (`Frontier`). -/
def fronteira_de_residuo_vazio {Θ : Type*} {P A B : Θ → Prop}
    (dP : ∀ θ, A θ → P θ) (dR : ∀ θ, B θ → ¬ P θ) (h : residuo A B = ∅) : Frontier P where
  R := {θ | A θ}
  inside := dP
  outside := fun θ hθ => by
    have hB : B θ := by
      by_contra hB
      have : θ ∈ residuo A B := ⟨hθ, hB⟩
      rw [h] at this
      exact this
    exact dR θ hB

/-! ## 2. Lei de coexistência: o teorema unificado `𝒯 = (C, D⁺, D⁻, R)` -/

/-- Forma proposta pelo titular. -/
structure UnifiedTheorem (C Positive Negative : Type)
    (Relation : C → Positive → Negative → Prop) where
  common : C
  positive : Positive
  negative : Negative
  unity : Relation common positive negative

/-- Desenvolvimento contextualizado de uma polaridade: `ctx ∧ hyp → (P ou ¬P)`. -/
structure Development (P : Prop) (s : Side) where
  ctx : Prop
  hyp : Prop
  deriv : ctx ∧ hyp → Closed P s

/-- Estrutura comum: um contexto **com testemunha**. -/
abbrev Common : Type := { c : Prop // c }

/-- Relação de unidade: os dois desenvolvimentos usam o mesmo contexto comum. -/
def SharedContext (P : Prop) : Common → Development P .prova → Development P .refutacao → Prop :=
  fun c d e => d.ctx = c.1 ∧ e.ctx = c.1

/-- `D⁺ ⊕ D⁻`: o operador de integração estrutural (não é `PSum`, não é escolha). -/
abbrev Unified (P : Prop) : Type :=
  UnifiedTheorem Common (Development P .prova) (Development P .refutacao) (SharedContext P)

/-- **Coexistência fundamentada**: o teorema que o objeto unificado entrega sem explosão —
as hipóteses residuais são incompatíveis. -/
theorem UnifiedTheorem.residuo_incompativel {P : Prop} (u : Unified P) :
    ¬ (u.positive.hyp ∧ u.negative.hyp) := by
  obtain ⟨⟨c, hc⟩, ⟨cp, hp, dp⟩, ⟨cn, hn, dn⟩, ⟨rp, rn⟩⟩ := u
  simp only at rp rn ⊢
  subst rp rn
  exact reducao_residual dp dn hc

/-- O conflito associado ao objeto unificado. -/
def UnifiedTheorem.conflict {P : Prop} (u : Unified P) : Conflict P :=
  ⟨u.positive.ctx ∧ u.positive.hyp, u.negative.ctx ∧ u.negative.hyp, u.positive.deriv,
    u.negative.deriv⟩

/-- Valor FDE `𝒯(P) = (E⁺, E⁻)` a partir das hipóteses residuais **certificadas** (literais). -/
def valorT (hypPosCertificada hypNegCertificada : Bool) : V4 :=
  ⟨hypPosCertificada, hypNegCertificada⟩

/-! ## 3. `FINAL_ROOT_MATH` genérico sobre qualquer família de problemas -/

/-- Especificação: problemas `P : ι → Prop` com contexto e hipóteses residuais **fixados**. -/
structure MathSpec (ι : Type) where
  P : ι → Prop
  ctx : ι → Prop
  hypPos : ι → Prop
  hypNeg : ι → Prop

/-- Um objeto unificado que respeita a especificação. -/
structure UnifiedFor {ι : Type} (S : MathSpec ι) (i : ι) where
  u : Unified (S.P i)
  ctx_eq : u.positive.ctx = S.ctx i
  pos_eq : u.positive.hyp = S.hypPos i
  neg_eq : u.negative.hyp = S.hypNeg i

/-- `FINAL_ROOT_MATH(S) := ∏ᵢ (D⁺ᵢ ⊕ D⁻ᵢ)`. -/
def FINAL_ROOT_MATH {ι : Type} (S : MathSpec ι) : Type := (i : ι) → UnifiedFor S i

/-- Teorema de coexistência de `FINAL_ROOT_MATH`: em cada problema, as hipóteses residuais
fixadas são incompatíveis. -/
theorem final_root_math_residuos {ι : Type} {S : MathSpec ι} (w : FINAL_ROOT_MATH S) (i : ι) :
    ¬ (S.hypPos i ∧ S.hypNeg i) := by
  have h := (w i).u.residuo_incompativel
  rw [(w i).pos_eq, (w i).neg_eq] at h
  exact h

/-- **Passagem para o clássico**: `FINAL_ROOT_MATH` mais uma decisão de cada resíduo (lado
literal) dá o lado fechado de cada problema. -/
theorem math_to_classical {ι : Type} {S : MathSpec ι} (w : FINAL_ROOT_MATH S)
    (side : ι → Side)
    (dec : ∀ i, Closed (S.hypPos i) .prova ∧ side i = .prova ∨
      Closed (S.hypNeg i) .prova ∧ side i = .refutacao) :
    ∀ i, Closed (S.P i) (side i) := by
  intro i
  obtain ⟨⟨⟨c, hc⟩, ⟨cp, hp, dp⟩, ⟨cn, hn, dn⟩, ⟨rp, rn⟩⟩, ce, pe, ne⟩ := w i
  simp only at rp rn ce pe ne
  rcases dec i with ⟨h, hs⟩ | ⟨h, hs⟩
  · rw [hs]
    rw [← pe] at h
    exact dp ⟨rp ▸ hc, h⟩
  · rw [hs]
    rw [← ne] at h
    exact dn ⟨rn ▸ hc, h⟩

/-- **Obrigação (não provada)**: correspondência entre a composição matemática e a estrutura de
validade, para a especificação `S` e os lados `side`. -/
def Correspondencia {ι : Type} (S : MathSpec ι) (side : ι → Side) : Prop :=
  Nonempty (FINAL_ROOT_MATH S) ↔ Nonempty (FINAL_ROOT ⟨ι, S.P, side⟩)

/-- **Guarda**: com hipóteses livres (`False`), todo problema tem objeto unificado. Por isso as
hipóteses residuais têm de vir fixadas na especificação. -/
def math_vacuo_sem_especificacao (P : Prop) : Unified P :=
  ⟨⟨True, trivial⟩, ⟨True, False, fun h => h.2.elim⟩, ⟨True, False, fun h => h.2.elim⟩,
    ⟨rfl, rfl⟩⟩

/-! ## 4. Instâncias concretas -/

open ATK.Conditional.Riemann ATK.UnifiedObligations Filter Topology

/-- **RH**: contexto comum = a convergência provada `D_N → D_∞`; `H⁺ = (D_∞ = 0)`,
`H⁻ = (D_∞ > 0)`. -/
noncomputable def unificadoRH : Unified RiemannHypothesis where
  common := ⟨Tendsto DN atTop (𝓝 (⨅ N, DN N)), ATK.RiemannConcrete.DN_tendsto_iInf⟩
  positive := ⟨Tendsto DN atTop (𝓝 (⨅ N, DN N)), (⨅ N, DN N) = 0,
    fun h => rh_unificada.mpr h.2⟩
  negative := ⟨Tendsto DN atTop (𝓝 (⨅ N, DN N)), 0 < ⨅ N, DN N,
    fun h => nao_rh_unificada.mpr h.2⟩
  unity := ⟨rfl, rfl⟩

/-- **Beal**: contexto comum = a equivalência com as caixas; `H⁺ = ∀ B, caixa B`,
`H⁻ = ∃ B, ¬ caixa B` (contraexemplo finito). -/
def unificadoBeal : Unified ATK.Conditional.Beal.BealConjecture where
  common := ⟨(ATK.Conditional.Beal.BealConjecture ↔ ∀ B, bealCaixa B), beal_iff_caixas⟩
  positive := ⟨(ATK.Conditional.Beal.BealConjecture ↔ ∀ B, bealCaixa B), ∀ B, bealCaixa B, fun h => h.1.mpr h.2⟩
  negative := ⟨(ATK.Conditional.Beal.BealConjecture ↔ ∀ B, bealCaixa B), ∃ B, ¬ bealCaixa B, fun h hB => by
    obtain ⟨B, hB'⟩ := h.2
    exact hB' (h.1.mp hB B)⟩
  unity := ⟨rfl, rfl⟩

/-- Conflito concreto RH × O1: `O1 → RH` e margem positiva `→ ¬RH`. -/
def conflitoRH_O1 : Conflict RiemannHypothesis :=
  ⟨UniformLogBound, ∃ ε : ℝ, 0 < ε ∧ ∀ N, ε ≤ DN N, O1_implica_rh,
    fun ⟨ε, hε, h⟩ => rh_refutacao_de_margem ε hε h⟩

/-- **Teorema produzido pelo conflito RH × O1**: a cota uniforme `D_N ≤ K/log(N+2)` e uma
margem positiva `D_N ≥ ε > 0` são incompatíveis. -/
theorem O1_exclui_margem : ¬ (UniformLogBound ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ N, ε ≤ DN N) :=
  conflitoRH_O1.incompat

/-- Especificação das sete linhas para `FINAL_ROOT_MATH`. RH e Beal com hipóteses fixadas; as
outras cinco ainda não têm desenvolvimentos no kernel (sem instância vazia). -/
noncomputable def specSeteParcial : MathSpec (Fin 2) where
  P := ![RiemannHypothesis, ATK.Conditional.Beal.BealConjecture]
  ctx := ![Tendsto DN atTop (𝓝 (⨅ N, DN N)), (ATK.Conditional.Beal.BealConjecture ↔ ∀ B, bealCaixa B)]
  hypPos := ![(⨅ N, DN N) = 0, ∀ B, bealCaixa B]
  hypNeg := ![0 < ⨅ N, DN N, ∃ B, ¬ bealCaixa B]

/-- `FINAL_ROOT_MATH` habitado nas duas linhas que têm desenvolvimentos no kernel (RH, Beal). -/
noncomputable def finalRootMathParcial : FINAL_ROOT_MATH specSeteParcial := fun i =>
  match i with
  | ⟨0, _⟩ => ⟨unificadoRH, rfl, rfl, rfl⟩
  | ⟨1, _⟩ => ⟨unificadoBeal, rfl, rfl, rfl⟩

end ATK.Coexistence

#print axioms ATK.Coexistence.Conflict.incompat
#print axioms ATK.Coexistence.regioes_disjuntas
#print axioms ATK.Coexistence.UnifiedTheorem.residuo_incompativel
#print axioms ATK.Coexistence.final_root_math_residuos
#print axioms ATK.Coexistence.math_to_classical
#print axioms ATK.Coexistence.O1_exclui_margem
#print axioms ATK.Coexistence.finalRootMathParcial

namespace ATK.Coexistence

theorem residual_empty_iff_coverage {Θ : Type*} (A B : Θ → Prop) :
    residuo A B = ∅ ↔ ∀ θ, A θ ∨ B θ := by
  classical
  constructor
  · intro h θ
    by_contra hn
    have hm : θ ∈ residuo A B :=
      ⟨fun ha => hn (Or.inl ha), fun hb => hn (Or.inr hb)⟩
    rw [h] at hm
    exact hm
  · intro h
    ext θ
    simp only [residuo, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hn => (h θ).elim hn.1 hn.2

theorem exact_polarity {Θ : Type*} {P A B : Θ → Prop}
    (dp : ∀ θ, A θ → P θ) (dn : ∀ θ, B θ → ¬ P θ)
    (h : residuo A B = ∅) :
    ∀ θ, (A θ ↔ P θ) ∧ (B θ ↔ ¬ P θ) := by
  intro θ
  have hc := (residual_empty_iff_coverage A B).mp h θ
  exact ⟨⟨dp θ, fun hp => hc.elim id (fun hb => (dn θ hb hp).elim)⟩,
    ⟨dn θ, fun hn => hc.elim (fun ha => (hn (dp θ ha)).elim) id⟩⟩

end ATK.Coexistence

#print axioms ATK.Coexistence.residual_empty_iff_coverage
#print axioms ATK.Coexistence.exact_polarity

namespace ATK.Coexistence
open Set

/-- Extended cardinality of the actual uncovered residual set. Infinite
    residuals remain infinite rather than collapsing to Nat.card = 0. -/
noncomputable def residualCard {Θ : Type*} (A B : Θ → Prop) : ENat :=
  (residuo A B).encard

theorem residualCard_exact {Θ : Type*} (A B : Θ → Prop) :
    residualCard A B ≤ 0 ↔ residuo A B = ∅ := by
  rw [residualCard,le_zero_iff,Set.encard_eq_zero]

theorem residualCard_coverage {Θ : Type*} (A B : Θ → Prop) :
    residualCard A B ≤ 0 ↔ ∀ θ, A θ ∨ B θ :=
  (residualCard_exact A B).trans (residual_empty_iff_coverage A B)

noncomputable def frontier_from_exact_card {Θ : Type*} {P A B : Θ → Prop}
    (dP : ∀ θ, A θ → P θ) (dR : ∀ θ, B θ → ¬ P θ)
    (h : residualCard A B ≤ 0) : ATK.ConvergenceLedger.Frontier P :=
  fronteira_de_residuo_vazio dP dR ((residualCard_exact A B).mp h)

end ATK.Coexistence
#print axioms ATK.Coexistence.residualCard_exact
#print axioms ATK.Coexistence.residualCard_coverage
#print axioms ATK.Coexistence.frontier_from_exact_card


/-! Compatibility-preserving recovery from the earlier experimental branch. Historical zero tags do not manufacture witnesses. -/
namespace ATK.Coexistence
/-- Cardinality of the actual uncovered parameter space, not a truth indicator. -/
noncomputable def residualCardinality {Θ : Type*} (A B : Θ → Prop) : Cardinal :=
  Cardinal.mk (↥(residuo A B))

theorem residualCardinality_zero {Θ : Type*} (A B : Θ → Prop) :
    residualCardinality A B = 0 ↔ residuo A B = ∅ := by
  classical
  rw [residualCardinality, Cardinal.mk_eq_zero_iff]
  constructor
  · intro h
    ext θ
    constructor
    · intro ht
      exact (h.false ⟨θ, ht⟩).elim
    · simp
  · intro h
    constructor
    intro θ
    have ht := θ.property
    rw [h] at ht
    exact ht

theorem residualCardinality_closed {Θ : Type*} (A B : Θ → Prop) :
    (0 ≤ residualCardinality A B ∧ residualCardinality A B < 1) ↔
      residuo A B = ∅ := by
  rw [← residualCardinality_zero]
  constructor
  · intro h
    exact Cardinal.lt_one_iff_zero.mp h.2
  · intro h
    rw [h]
    exact ⟨le_rfl, zero_lt_one⟩



open ATK.Conditional.Riemann ATK.UnifiedObligations Filter Topology
/-- Exact ordered terminal region of the genuine Riemann residual. -/
def rhClosedFrontier : Prop := 0 ≤ (⨅ N, DN N) ∧ (⨅ N, DN N) ≤ 0

theorem rhClosedFrontier_iff : rhClosedFrontier ↔ RiemannHypothesis := by
  constructor
  · intro h
    exact rh_unificada.mpr (le_antisymm h.2 h.1)
  · intro h
    unfold rhClosedFrontier
    rw [rh_unificada.mp h]
    exact ⟨le_rfl, le_rfl⟩


end ATK.Coexistence
