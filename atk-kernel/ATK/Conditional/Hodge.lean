import ATK.OrientedZero
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Basic

/-!
# Condicional — Conjectura de Hodge

A Mathlib não tem cohomologia de Hodge de variedades projetivas; o enunciado é relativo a
um `HodgeModel` (fidelidade: PARAMÉTRICA).

Forma condicional:

  `KnownCases M → MiddleCodimension M → HodgeConjecture M`

* `KnownCases` (PONTE; casos já provados):
  p = 0 e p ≥ dim X (triviais), p = 1 (Lefschetz (1,1), 1924),
  p = dim X − 1 (Lefschetz difícil + (1,1)).
* `MiddleCodimension` (ABERTA): 2 ≤ p ≤ dim X − 2. O primeiro caso em aberto é p = 2 em
  dimensão 4. O terminal `ConcreteAlgebraicityPayload` do `m-core-hodge` mira aqui.
-/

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

/-- Actual witness of a nonalgebraic rational Hodge class, not a truth indicator. -/
structure HodgeObstruction (M : HodgeModel.{u,v}) where
  X : M.Variety
  smooth : M.SmoothProjective X
  p : ℕ
  a : M.Class X p
  isHodge : M.IsHodge a
  notAlgebraic : ¬ M.IsAlgebraic a

noncomputable def hodgeDefect (M : HodgeModel.{u,v}) : ENat :=
  ENat.card (HodgeObstruction M)

/-- Actual original target redefined as a bound on the extended cardinal. -/
def HodgeConjectureQ (M : HodgeModel.{u,v}) : Prop := ATK.OrientedZero.QualifiedZero .algebraicCycle (hodgeDefect M)

theorem hodgeClassical_iff (M : HodgeModel.{u,v}) :
    HodgeConjectureQ M ↔ HodgeConjecture M := by
  unfold HodgeConjectureQ hodgeDefect
  rw [ATK.OrientedZero.qualified_iff,ENat.card_eq_zero_iff_empty]
  constructor
  · intro h X hs p a ha
    by_contra hn
    exact h.false ⟨X,hs,p,a,ha,hn⟩
  · intro h
    exact ⟨fun w => w.notAlgebraic (h w.X w.smooth w.p w.a w.isHodge)⟩

/-- PONTE: casos conhecidos (p ≤ 1 ou p ≥ dim X − 1). -/
def KnownCases (M : HodgeModel.{u, v}) : Prop :=
  ∀ X, M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p),
    (p ≤ 1 ∨ M.dim X ≤ p + 1) → M.IsHodge α → M.IsAlgebraic α

/-- HIPÓTESE ABERTA: codimensões do meio, 2 ≤ p ≤ dim X − 2. -/
def MiddleCodimension (M : HodgeModel.{u, v}) : Prop :=
  ∀ X, M.SmoothProjective X → ∀ (p : ℕ) (α : M.Class X p),
    2 ≤ p → p + 2 ≤ M.dim X → M.IsHodge α → M.IsAlgebraic α

/-- The middle obstruction is a subset of the actual full obstruction. -/
def MiddleObstruction (M : HodgeModel.{u,v}) :=
  {w : HodgeObstruction M // 2 ≤ w.p ∧ w.p+2 ≤ M.dim w.X}

noncomputable def middleDefect (M : HodgeModel.{u,v}) : ENat :=
  ENat.card (MiddleObstruction M)

def MiddleCodimensionQ (M : HodgeModel.{u,v}) : Prop := ATK.OrientedZero.QualifiedZero .algebraicCycle (middleDefect M)

theorem middleClassical_iff (M : HodgeModel.{u,v}) :
    MiddleCodimensionQ M ↔ MiddleCodimension M := by
  unfold MiddleCodimensionQ middleDefect
  rw [ATK.OrientedZero.qualified_iff,ENat.card_eq_zero_iff_empty]
  constructor
  · intro h X hs p a hl hh ha
    by_contra hn
    exact h.false ⟨⟨X,hs,p,a,ha,hn⟩,hl,hh⟩
  · intro h
    exact ⟨fun w => w.val.notAlgebraic
      (h w.val.X w.val.smooth w.val.p w.val.a w.property.1 w.property.2 w.val.isHodge)⟩

/-- **Condicional Hodge.** -/
theorem hodge_conditional {M : HodgeModel.{u, v}}
    (hBridge : KnownCases M) (hOpen : MiddleCodimension M) : HodgeConjecture M := by
  intro X hX p α hα
  by_cases h1 : p ≤ 1
  · exact hBridge X hX p α (Or.inl h1) hα
  by_cases h2 : M.dim X ≤ p + 1
  · exact hBridge X hX p α (Or.inr h2) hα
  exact hOpen X hX p α (by omega) (by omega) hα

/-- **Condicional Hodge.** -/
theorem hodge_conditionalQ {M : HodgeModel.{u, v}}
    (hBridge : KnownCases M) (hOpen : MiddleCodimensionQ M) : HodgeConjectureQ M := by
  apply (hodgeClassical_iff M).mpr
  have hOpenC := (middleClassical_iff M).mp hOpen
  intro X hX p α hα
  by_cases h1 : p ≤ 1
  · exact hBridge X hX p α (Or.inl h1) hα
  by_cases h2 : M.dim X ≤ p + 1
  · exact hBridge X hX p α (Or.inr h2) hα
  exact hOpenC X hX p α (by omega) (by omega) hα

end ATK.Conditional.Hodge

#print axioms ATK.Conditional.Hodge.hodge_conditional

#print axioms ATK.Conditional.Hodge.hodgeClassical_iff
#print axioms ATK.Conditional.Hodge.middleClassical_iff
