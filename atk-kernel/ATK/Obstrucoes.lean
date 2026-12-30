import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.Data.Set.Card
import Mathlib.Basic.ENNReal.Basic
import Mathlib.SetTheory.Cardinal.Finite
import ATK.ResiduosExatos

/-!
# Espaços de obstrução: enunciado ⟺ obstrução vazia (prova) e elemento da obstrução ⟹ refutação

Cada problema recebe um espaço de obstrução 𝒪ᵢ definido literalmente a partir de `ATK.Conditional.*`, com
`enunciado ↔ ¬ 𝒪ᵢ` demonstrado. Um habitante de 𝒪ᵢ é exatamente uma testemunha de refutação; a ausência de
habitantes é exatamente a prova. Quando há resíduo exato (`ATK.ResiduosExatos`), a obstrução encolhe para a do
resíduo (Hodge: só codimensão do meio; BSD: só posto ≥ 2 e fórmula refinada).

O produto dos sete não é estrutura nova: é `ATK.ClosureLinks.TerminalWitness (fun i => ¬ 𝒪ᵢ)`, transportado aos
enunciados por `transferTerminal` com as equivalências abaixo.

Riemann: `inf_zero_iff_sem_obstrucao` é o lema geral; com `ATK.NecessidadeRH.rh_iff_iInf_DN` e `DN_nonneg` dá
`RH ↔ ¬ ∃ ε > 0, ∀ N, ε ≤ D_N` (uma linha; fica fora deste arquivo para não puxar a cadeia pesada para a auditoria).
-/

open scoped ENNReal

namespace ATK.Obstrucoes

universe u v w

section Beal
open ATK.Conditional.Beal

/-- Obstrução de Beal: solução primitiva com expoentes maiores que 2. -/
def ObstrucaoBeal (a b c x y z : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 2 < x ∧ 2 < y ∧ 2 < z ∧ a ^ x + b ^ y = c ^ z ∧ Nat.gcd a (Nat.gcd b c) = 1

theorem beal_iff_sem_obstrucao : BealConjecture ↔ ∀ a b c x y z, ¬ ObstrucaoBeal a b c x y z := by
  rw [beal_iff_gcdLowerBound]
  constructor
  · rintro h a b c x y z ⟨ha, hb, hc, hx, hy, hz, he, hg⟩
    have h1 := h a b c x y z ha hb hc hx hy hz he
    omega
  · intro h a b c x y z ha hb hc hx hy hz he
    have hpos : 0 < Nat.gcd a (Nat.gcd b c) := Nat.gcd_pos_of_pos_left _ ha
    by_contra hle
    exact h a b c x y z ⟨ha, hb, hc, hx, hy, hz, he, by omega⟩

/-- Um habitante da obstrução refuta Beal. -/
theorem refuta_beal {a b c x y z : ℕ} (h : ObstrucaoBeal a b c x y z) : ¬ BealConjecture :=
  fun hB => beal_iff_sem_obstrucao.mp hB a b c x y z h

end Beal

section Hodge
open ATK.Conditional.Hodge

/-- Obstrução de Hodge: classe de Hodge não algébrica numa variedade projetiva lisa. -/
def ObstrucaoHodge (M : HodgeModel.{u, v}) : Prop :=
  ∃ X, M.SmoothProjective X ∧ ∃ (p : ℕ) (α : M.Class X p), M.IsHodge α ∧ ¬ M.IsAlgebraic α

theorem hodge_iff_sem_obstrucao (M : HodgeModel.{u, v}) : HodgeConjecture M ↔ ¬ ObstrucaoHodge M := by
  constructor
  · rintro h ⟨X, hX, p, α, hH, hA⟩
    exact hA (h X hX p α hH)
  · intro h X hX p α hH
    by_contra hA
    exact h ⟨X, hX, p, α, hH, hA⟩

theorem hodge_iff_sem_obstrucaoQ (M : HodgeModel.{u, v}) : HodgeConjectureQ M ↔ ¬ ObstrucaoHodge M := by
  rw [hodgeClassical_iff M]
  constructor
  · rintro h ⟨X, hX, p, α, hH, hA⟩
    exact hA (h X hX p α hH)
  · intro h X hX p α hH
    by_contra hA
    exact h ⟨X, hX, p, α, hH, hA⟩

/-- Obstrução residual de Hodge: só codimensão do meio (2 ≤ p, p + 2 ≤ dim). -/
def ObstrucaoHodgeMeio (M : HodgeModel.{u, v}) : Prop :=
  ∃ X, M.SmoothProjective X ∧ ∃ (p : ℕ) (α : M.Class X p),
    2 ≤ p ∧ p + 2 ≤ M.dim X ∧ M.IsHodge α ∧ ¬ M.IsAlgebraic α

/-- **Com B5, a obstrução de Hodge encolhe para a do meio.** -/
theorem hodge_iff_sem_obstrucao_meio {M : HodgeModel.{u, v}} (hB5 : KnownCases M) :
    HodgeConjecture M ↔ ¬ ObstrucaoHodgeMeio M := by
  rw [ATK.ResiduosExatos.hodge_residuo hB5]
  constructor
  · rintro h ⟨X, hX, p, α, h2, hd, hH, hA⟩
    exact hA (h X hX p α h2 hd hH)
  · intro h X hX p α h2 hd hH
    by_contra hA
    exact h ⟨X, hX, p, α, h2, hd, hH, hA⟩

/-- **Com B5, a obstrução de Hodge encolhe para a do meio.** -/
theorem hodge_iff_sem_obstrucao_meioQ {M : HodgeModel.{u, v}} (hB5 : KnownCases M) :
    HodgeConjectureQ M ↔ ¬ ObstrucaoHodgeMeio M := (hodgeClassical_iff M).trans (hodge_iff_sem_obstrucao_meio hB5)

end Hodge

section BSD
open ATK.Conditional.BSD

/-- Exact natural directional residual; both directions are retained. -/
def rankDistance (a b : ℕ) : ℕ := (a-b)+(b-a)

theorem rankDistance_symm (a b : ℕ) : rankDistance a b = rankDistance b a := by
  unfold rankDistance
  omega

theorem rankDistance_lt_one_iff (a b : ℕ) : rankDistance a b < 1 ↔ a=b := by
  unfold rankDistance
  omega

theorem rankDistance_pos_iff (a b : ℕ) : 0 < rankDistance a b ↔ a ≠ b := by
  unfold rankDistance
  omega

/-- Obstrução de BSD: curva com posto analítico ≠ posto, ou sem a fórmula refinada. -/
def ObstrucaoBSD (M : BSDModel.{u}) : Prop :=
  ∃ E, M.analyticRank E ≠ M.rank E ∨ ¬ M.RefinedFormula E

/-- Same original obstruction definition, now driven by a genuine natural residual. -/
def ObstrucaoBSDQ (M : BSDModel.{u}) : Prop :=
  ∃ E, 0 < rankDistance (M.analyticRank E) (M.rank E) ∨ ¬ M.RefinedFormula E

theorem obstrucaoBSD_iff_classical (M : BSDModel.{u}) :
    ObstrucaoBSDQ M ↔ ∃ E, M.analyticRank E ≠ M.rank E ∨ ¬ M.RefinedFormula E := by
  unfold ObstrucaoBSDQ
  simp only [rankDistance_pos_iff]

theorem bsd_iff_sem_obstrucao (M : BSDModel.{u}) : BSDFull M ↔ ¬ ObstrucaoBSD M := by
  unfold BSDFull BSDRank
  constructor
  · rintro ⟨hR, hF⟩ ⟨E, hE | hE⟩
    · exact hE (hR E)
    · exact hE (hF E)
  · intro h
    refine ⟨fun E => ?_, fun E => ?_⟩
    · by_contra hE
      exact h ⟨E, Or.inl hE⟩
    · by_contra hE
      exact h ⟨E, Or.inr hE⟩

theorem bsd_iff_sem_obstrucaoQ (M : BSDModel.{u}) : BSDFull M ↔ ¬ ObstrucaoBSDQ M := by
  rw [obstrucaoBSD_iff_classical]
  exact bsd_iff_sem_obstrucao M

/-- Obstrução residual de BSD: posto analítico ≥ 2 com posto diferente, ou fórmula refinada falhando. -/
def ObstrucaoBSDResiduo (M : BSDModel.{u}) : Prop :=
  ∃ E, (2 ≤ M.analyticRank E ∧ M.rank E ≠ M.analyticRank E) ∨ ¬ M.RefinedFormula E

/-- Obstrução residual de BSD: posto analítico ≥ 2 com posto diferente, ou fórmula refinada falhando. -/
def ObstrucaoBSDResiduoQ (M : BSDModel.{u}) : Prop :=
  ∃ E, (2 ≤ M.analyticRank E ∧ 0 < rankDistance (M.rank E) (M.analyticRank E)) ∨ ¬ M.RefinedFormula E

theorem obstrucaoBSDResiduo_iff_classical (M : BSDModel.{u}) :
    ObstrucaoBSDResiduoQ M ↔ ∃ E, (2 ≤ M.analyticRank E ∧ M.rank E ≠ M.analyticRank E) ∨ ¬ M.RefinedFormula E := by
  unfold ObstrucaoBSDResiduoQ
  simp only [rankDistance_pos_iff]

/-- **Com B6 (GZK), a obstrução de BSD encolhe para posto ≥ 2 e fórmula refinada.** -/
theorem bsd_iff_sem_obstrucao_residuo {M : BSDModel.{u}} (hB6 : GrossZagierKolyvagin M) :
    BSDFull M ↔ ¬ ObstrucaoBSDResiduo M := by
  rw [ATK.ResiduosExatos.bsd_residuo hB6]
  unfold RankOpen RefinedOpen
  constructor
  · rintro ⟨hR, hF⟩ ⟨E, ⟨h2, hne⟩ | hE⟩
    · exact hne (hR E h2)
    · exact hE (hF E)
  · intro h
    refine ⟨fun E h2 => ?_, fun E => ?_⟩
    · by_contra hne
      exact h ⟨E, Or.inl ⟨h2, hne⟩⟩
    · by_contra hE
      exact h ⟨E, Or.inr hE⟩

/-- **Com B6 (GZK), a obstrução de BSD encolhe para posto ≥ 2 e fórmula refinada.** -/
theorem bsd_iff_sem_obstrucao_residuoQ {M : BSDModel.{u}} (hB6 : GrossZagierKolyvagin M) :
    BSDFull M ↔ ¬ ObstrucaoBSDResiduoQ M := by
  rw [obstrucaoBSDResiduo_iff_classical, ATK.ResiduosExatos.bsd_residuo hB6]
  unfold RefinedOpen
  unfold RankOpen
  constructor
  · rintro ⟨hR, hF⟩ ⟨E, ⟨h2, hne⟩ | hE⟩
    · exact hne (hR E h2)
    · exact hE (hF E)
  · intro h
    refine ⟨fun E h2 => ?_, fun E => ?_⟩
    · by_contra hne
      exact h ⟨E, Or.inl ⟨h2, hne⟩⟩
    · by_contra hE
      exact h ⟨E, Or.inr hE⟩

end BSD

section PvsNP
open ATK.Conditional.PvsNP

/-- Actual language residual, not absence of a currently known algorithm. -/
def PNPResidual (M : ComplexityModel.{u}) : Set M.Lang := M.NP \ M.P

noncomputable def pnpResidualCard (M : ComplexityModel.{u}) : ENat := (PNPResidual M).encard

theorem pnpResidual_empty_iff (M : ComplexityModel.{u}) :
    PNPResidual M = ∅ ↔ M.NP ⊆ M.P := Set.diff_eq_empty


/-- Exact computational zero: the actual NP\P residual is empty, not an
    unresolved algorithm search. -/
def pnpQualifiedEquality (M : ComplexityModel.{u}) : Prop :=
  ATK.OrientedZero.QualifiedZero .computational (pnpResidualCard M)

theorem pnpQualifiedEquality_iff (M : ComplexityModel.{u}) :
    pnpQualifiedEquality M ↔ M.P = M.NP := by
  unfold pnpQualifiedEquality pnpResidualCard
  rw [ATK.OrientedZero.qualified_iff,Set.encard_eq_zero,pnpResidual_empty_iff]
  exact ⟨fun h => Set.Subset.antisymm M.P_subset_NP h,fun h => h.symm.subset⟩

#print axioms pnpQualifiedEquality_iff

theorem pnpResidualCard_zero_iff (M : ComplexityModel.{u}) :
    pnpResidualCard M ≤ 0 ↔ M.P = M.NP := by
  rw [le_zero_iff,← ATK.OrientedZero.qualified_iff .computational]
  exact pnpQualifiedEquality_iff M

theorem pnpResidualCard_positive_iff (M : ComplexityModel.{u}) :
    0 < pnpResidualCard M ↔ PneNP M := by
  rw [← not_le,pnpResidualCard_zero_iff]
  rfl



/-- Obstrução à separação: SAT em P. Com Cook–Levin, P ≠ NP ⟺ não há essa obstrução. -/
theorem pnp_iff_sem_obstrucao {M : ComplexityModel.{u}} {SAT : M.Lang} (hB4 : CookLevin M SAT) :
    PneNP M ↔ ¬ (SAT ∈ M.P) :=
  pneNP_iff_sat_not_in_P hB4

end PvsNP

section Riemann

/-- Lema geral para a linha de Riemann: para `D ≥ 0`, `inf D = 0` ⟺ não existe `ε > 0` abaixo de todo `D N`.
Com `rh_iff_iInf_DN`, a obstrução de RH é um `ε > 0` com `ε ≤ D_N` para todo `N`. -/
theorem inf_zero_iff_sem_obstrucao (D : ℕ → ℝ) (hD : ∀ N, 0 ≤ D N) :
    (⨅ N, D N) = 0 ↔ ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ N, ε ≤ D N := by
  have hB : BddBelow (Set.range D) := ⟨0, by rintro _ ⟨N, rfl⟩; exact hD N⟩
  constructor
  · rintro h ⟨ε, hε, hle⟩
    obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt (show (⨅ N, D N) < ε by rw [h]; exact hε)
    exact absurd (hle N) (not_le.mpr hN)
  · intro h
    apply le_antisymm
    · by_contra hpos
      exact h ⟨⨅ N, D N, not_le.mp hpos, fun N => ciInf_le hB N⟩
    · exact le_ciInf hD

end Riemann

end ATK.Obstrucoes

namespace ATK.Obstrucoes

universe u v

/-- Exact extended cardinality of a genuine witness type. -/
noncomputable def witnessCount (A : Type u) : ℕ∞ := ENat.card A

theorem witnessCount_zero (A : Type u) :
    witnessCount A = 0 ↔ IsEmpty A := by
  unfold witnessCount
  exact ENat.card_eq_zero_iff_empty A

theorem witnessCount_bounds (A : Type u) :
    0 ≤ witnessCount A ∧ witnessCount A ≤ ⊤ :=
  ⟨bot_le, le_top⟩

def BealWitness := { t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ //
  ObstrucaoBeal t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 }

theorem beal_count_zero :
    ATK.Conditional.Beal.BealConjectureQ ↔ witnessCount BealWitness = 0 := by
  rw [ATK.Conditional.Beal.beal_iff_classical, witnessCount_zero, beal_iff_sem_obstrucao]
  constructor
  · intro h
    exact ⟨fun t => h _ _ _ _ _ _ t.property⟩
  · intro h a b c x y z ho
    exact h.false ⟨(a,b,c,x,y,z),ho⟩

def BSDWitness (M : ATK.Conditional.BSD.BSDModel.{u}) :=
  { E : M.Curve // 0 < rankDistance (M.analyticRank E) (M.rank E) ∨ ¬ M.RefinedFormula E }

theorem bsd_count_zero (M : ATK.Conditional.BSD.BSDModel.{u}) :
    ATK.Conditional.BSD.BSDFull M ↔ witnessCount (BSDWitness M) = 0 := by
  rw [witnessCount_zero, bsd_iff_sem_obstrucaoQ]
  constructor
  · intro h
    exact ⟨fun E => h ⟨E.val,E.property⟩⟩
  · rintro h ⟨E,hE⟩
    exact h.false ⟨E,hE⟩

end ATK.Obstrucoes

#print axioms ATK.Obstrucoes.beal_count_zero
#print axioms ATK.Obstrucoes.bsd_count_zero

#print axioms ATK.Obstrucoes.rankDistance_symm
#print axioms ATK.Obstrucoes.rankDistance_lt_one_iff
#print axioms ATK.Obstrucoes.rankDistance_pos_iff
#print axioms ATK.Obstrucoes.obstrucaoBSD_iff_classical
#print axioms ATK.Obstrucoes.obstrucaoBSDResiduo_iff_classical

#print axioms ATK.Obstrucoes.pnpResidual_empty_iff
#print axioms ATK.Obstrucoes.pnpResidualCard_zero_iff
#print axioms ATK.Obstrucoes.pnpResidualCard_positive_iff


/-! Compatibility-preserving recovery from the earlier experimental branch. Historical zero tags do not manufacture witnesses. -/
namespace ATK.Obstrucoes
universe u v
open ATK.Conditional.BSD ATK.Conditional.Hodge
theorem obstrucaoBeal_classical (a b c x y z : ℕ) :
    ObstrucaoBeal a b c x y z ↔
    0 < a ∧ 0 < b ∧ 0 < c ∧ 2 < x ∧ 2 < y ∧ 2 < z ∧
    a ^ x + b ^ y = c ^ z ∧ Nat.gcd a (Nat.gcd b c) = 1 := Iff.rfl

def HodgeResidual (M : HodgeModel.{u, v}) (X : M.Variety) (p : ℕ) :=
  { α : M.Class X p // M.IsHodge α ∧ ¬ M.IsAlgebraic α }

theorem obstrucaoHodge_classical (M : HodgeModel.{u, v}) :
    ObstrucaoHodge M ↔ ∃ X, M.SmoothProjective X ∧
      ∃ (p : ℕ) (α : M.Class X p), M.IsHodge α ∧ ¬ M.IsAlgebraic α := Iff.rfl

def rankResidual (M : BSDModel.{u}) (E : M.Curve) : ℕ :=
  rankDistance (M.analyticRank E) (M.rank E)

theorem rankResidual_positive (M : BSDModel.{u}) (E : M.Curve) :
    1 ≤ rankResidual M E ↔ M.analyticRank E ≠ M.rank E := by
  unfold rankResidual
  exact rankDistance_pos_iff _ _

theorem rankResidual_closed (M : BSDModel.{u}) (E : M.Curve) :
    (0 ≤ rankResidual M E ∧ rankResidual M E < 1) ↔
      M.analyticRank E = M.rank E := by
  constructor
  · intro h
    exact (rankDistance_lt_one_iff _ _).mp h.2
  · intro h
    exact ⟨Nat.zero_le _, (rankDistance_lt_one_iff _ _).mpr h⟩

theorem obstrucaoBSD_classical (M : BSDModel.{u}) :
    ObstrucaoBSD M ↔ ∃ E, M.analyticRank E ≠ M.rank E ∨ ¬ M.RefinedFormula E :=
  Iff.rfl
end ATK.Obstrucoes

namespace ATK.Obstrucoes
universe u v
open ATK.Conditional.Hodge
noncomputable def hodgeResidualCount (M : HodgeModel.{u,v}) (X : M.Variety) (p : ℕ) : ℕ∞ :=
  witnessCount (HodgeResidual M X p)
theorem hodgeResidualCount_zero (M : HodgeModel.{u,v}) :
    HodgeConjectureQ M ↔ ∀ X, M.SmoothProjective X → ∀ p, hodgeResidualCount M X p = 0 := by
  constructor
  · intro h X hX p
    apply (witnessCount_zero _).mpr
    exact ⟨fun a => a.property.2 (((hodgeClassical_iff M).mp h) X hX p a.val a.property.1)⟩
  · intro h
    apply (hodgeClassical_iff M).mpr
    intro X hX p a ha
    by_contra hn
    exact ((witnessCount_zero _).mp (h X hX p)).false ⟨a,ha,hn⟩
end ATK.Obstrucoes
#print axioms ATK.Obstrucoes.hodgeResidualCount_zero



namespace ATK.Obstrucoes
universe u

/-- Preserve the full cardinal before projecting to extended naturals. -/
noncomputable def fullWitnessCard (A : Type u) : Cardinal.{u} := Cardinal.mk A

theorem witnessCount_projection (A : Type u) :
    witnessCount A = Cardinal.toENat (fullWitnessCard A) := rfl

theorem witnessCount_finite_exact (A : Type u) (n : ℕ) :
    witnessCount A = (n : ℕ∞) ↔ fullWitnessCard A = (n : Cardinal) := by
  unfold witnessCount fullWitnessCard
  exact Cardinal.toENat_eq_natCast

theorem witnessCount_infinite_exact (A : Type u) :
    witnessCount A = ⊤ ↔ Cardinal.aleph0 ≤ fullWitnessCard A := by
  unfold witnessCount fullWitnessCard
  exact Cardinal.toENat_eq_top

end ATK.Obstrucoes
#print axioms ATK.Obstrucoes.witnessCount_finite_exact
#print axioms ATK.Obstrucoes.witnessCount_infinite_exact
