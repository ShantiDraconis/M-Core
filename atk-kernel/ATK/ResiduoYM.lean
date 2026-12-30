import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.ENNReal.Basic
import ATK.Conditional.YangMills

/-!
# Yang–Mills: resíduo exato

`ATK.Conditional.YangMills.ym_conditional` só dá um sentido: `OSReconstruction → ConstructiveYM4D → ClayYM`.
O sentido recíproco (o enunciado dá a construção 4D) pede a recíproca de Osterwalder–Schrader:
uma teoria de Wightman com lacuna `Δ` vem de funções de Schwinger com os axiomas OS
(Osterwalder–Schrader 1973, Wightman ⇒ Schwinger), e a lacuna espectral dá agrupamento exponencial
de taxa `Δ` (Glimm–Jaffe, *Quantum Physics*, 2ª ed. 1987, cap. 6). É uma ponte publicada, não
formalizada: `OSConverse`. No modelo, `Euclidean` é o tipo dos dados euclidianos (funções de Schwinger).

* `O8_de_clay`: com `OSConverse`, `ClayYM → ConstructiveYM4D` (O8 não é mais forte que o problema);
* `ym_iff_O8`: com B7 e `OSConverse`, **`ClayYM ⟺ ConstructiveYM4D`** — resíduo exato, como o de NS
  em `ATK.PonteNS.produtorO3_iff` (dado `EnstrofiaGlobal`);
* `O8_iff_sem_obstrucao`: forma-testemunha da refutação de O8 (um grupo compacto simples sem medida
  OS com agrupamento exponencial).

Nada aqui prova nem refuta Yang–Mills.
-/

open scoped ENNReal

namespace ATK.ResiduoYM

open ATK.Conditional.YangMills

universe u v w

/-- **PONTE (recíproca de Osterwalder–Schrader + agrupamento exponencial)**: toda teoria quântica de
Yang–Mills com lacuna `Δ > 0` vem de dados euclidianos com os axiomas OS cujas correlações decaem com
taxa `Δ`. -/
def OSConverse (M : YMModel.{u, v, w}) : Prop :=
  ∀ G T, M.IsQuantumYM G T → ∀ Δ : ℝ, 0 < Δ → M.GapAtLeast T Δ →
    ∃ μ, M.OSAxioms G μ ∧ M.ClusterRate μ Δ

/-- Com a recíproca de OS, o enunciado de Clay dá a construção 4D. -/
theorem O8_de_clay {M : YMModel.{u, v, w}} (hC : OSConverse M) (h : ClayYM M) :
    ConstructiveYM4D M := by
  intro G hG
  obtain ⟨T, hT, Δ, hΔ, hgap⟩ := h G hG
  obtain ⟨μ, hOS, hc⟩ := hC G T hT Δ hΔ hgap
  exact ⟨μ, hOS, Δ, hΔ, hc⟩

/-- Com a recíproca de OS, o enunciado de Clay dá a construção 4D. -/
theorem O8_de_clayQ {M : YMModel.{u, v, w}} (hC : OSConverse M) (h : ClayYMQ M) :
    ConstructiveYM4DQ M := by
  intro G hG
  obtain ⟨T, hT, Δ, hΔ, hgap⟩ := (physicalGapMargin_pos_iff M G).mp (h G hG)
  obtain ⟨μ, hOS, hc⟩ := hC G T hT Δ hΔ hgap
  exact (clusterRateMargin_pos_iff M G).mpr ⟨μ, hOS, Δ, hΔ, hc⟩

/-- **Resíduo exato de Yang–Mills**: com OS nos dois sentidos, `ClayYM ⟺ ConstructiveYM4D`. -/
theorem ym_iff_O8 {M : YMModel.{u, v, w}} (hB7 : OSReconstruction M) (hC : OSConverse M) :
    ClayYM M ↔ ConstructiveYM4D M :=
  ⟨O8_de_clay hC, ym_conditional hB7⟩

/-- Refutar O8 é refutar Yang–Mills, e vice-versa (com as duas pontes). -/
theorem refuta_O8_iff {M : YMModel.{u, v, w}} (hB7 : OSReconstruction M) (hC : OSConverse M) :
    ¬ ConstructiveYM4D M ↔ ¬ ClayYM M :=
  not_congr (ym_iff_O8 hB7 hC).symm

/-- Obstrução a O8: um grupo compacto simples sem dados OS com agrupamento exponencial. -/
def ObstrucaoO8 (M : YMModel.{u, v, w}) : Prop :=
  ∃ G, M.CompactSimple G ∧ ∀ μ, M.OSAxioms G μ → ∀ m : ℝ, 0 < m → ¬ M.ClusterRate μ m

/-- O8 ⟺ obstrução vazia. -/
theorem O8_iff_sem_obstrucao (M : YMModel.{u, v, w}) : ConstructiveYM4D M ↔ ¬ ObstrucaoO8 M := by
  constructor
  · rintro h ⟨G, hG, hno⟩
    obtain ⟨μ, hOS, m, hm, hc⟩ := h G hG
    exact hno μ hOS m hm hc
  · intro h G hG
    exact Classical.byContradiction fun hne =>
      h ⟨G, hG, fun μ hOS m hm hc => hne ⟨μ, hOS, m, hm, hc⟩⟩

/-- O8 ⟺ obstrução vazia. -/
theorem O8_iff_sem_obstrucaoQ (M : YMModel.{u, v, w}) : ConstructiveYM4DQ M ↔ ¬ ObstrucaoO8 M := by
  constructor
  · rintro h ⟨G, hG, hno⟩
    obtain ⟨μ, hOS, m, hm, hc⟩ := (clusterRateMargin_pos_iff M G).mp (h G hG)
    exact hno μ hOS m hm hc
  · intro h G hG
    apply (clusterRateMargin_pos_iff M G).mpr
    exact Classical.byContradiction fun hne =>
      h ⟨G, hG, fun μ hOS m hm hc => hne ⟨μ, hOS, m, hm, hc⟩⟩

end ATK.ResiduoYM

#print axioms ATK.ResiduoYM.O8_de_clay
#print axioms ATK.ResiduoYM.ym_iff_O8
#print axioms ATK.ResiduoYM.refuta_O8_iff
#print axioms ATK.ResiduoYM.O8_iff_sem_obstrucao

namespace ATK.ResiduoYM
open ATK.Conditional.YangMills
universe u v w

/-- Supremum of actual admissible positive clustering rates; empty supremum is zero. -/
noncomputable def exactClusterEnvelope (M : YMModel.{u,v,w}) (G : M.Group) : ℝ≥0∞ :=
  sSup {x : ℝ≥0∞ | ∃ μ, M.OSAxioms G μ ∧ ∃ m : ℝ, 0 < m ∧
    M.ClusterRate μ m ∧ x = ENNReal.ofReal m}

theorem exactClusterEnvelope_bounds (M : YMModel.{u,v,w}) (G : M.Group) :
    0 ≤ exactClusterEnvelope M G ∧ exactClusterEnvelope M G ≤ ⊤ :=
  ⟨bot_le, le_top⟩

theorem exactClusterEnvelope_positive (M : YMModel.{u,v,w}) (G : M.Group) :
    0 < exactClusterEnvelope M G ↔
      ∃ μ, M.OSAxioms G μ ∧ ∃ m : ℝ, 0 < m ∧ M.ClusterRate μ m := by
  constructor
  · intro h
    by_contra hn
    have hz : exactClusterEnvelope M G ≤ 0 := by
      apply sSup_le
      rintro x ⟨μ,hOS,m,hm,hc,hx⟩
      exact (hn ⟨μ,hOS,m,hm,hc⟩).elim
    exact (not_lt_of_ge hz) h
  · rintro ⟨μ,hOS,m,hm,hc⟩
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hm)
      (le_sSup ⟨μ,hOS,m,hm,hc,rfl⟩)

/-- Actual finite positive clustering rate with its original OS evidence. -/
structure ClusterWitness (M : YMModel.{u,v,w}) (G : M.Group) where
  data : M.Euclidean
  os : M.OSAxioms G data
  rate : ℝ
  positive : 0 < rate
  clustering : M.ClusterRate data rate

theorem ClusterWitness.bounds {M : YMModel.{u,v,w}} {G : M.Group}
    (q : ClusterWitness M G) :
    0 < ENNReal.ofReal q.rate ∧
    ENNReal.ofReal q.rate ≤ exactClusterEnvelope M G ∧
    ENNReal.ofReal q.rate < ⊤ :=
  ⟨ENNReal.ofReal_pos.mpr q.positive,
    le_sSup ⟨q.data,q.os,q.rate,q.positive,q.clustering,rfl⟩,
    ENNReal.ofReal_lt_top⟩

theorem O8_iff_clusterWitness (M : YMModel.{u,v,w}) :
    ConstructiveYM4DQ M ↔ ∀ G, M.CompactSimple G → Nonempty (ClusterWitness M G) := by
  rw [constructiveYM4D_iff_classical M]
  constructor
  · intro h G hG
    obtain ⟨μ,hOS,m,hm,hc⟩ := h G hG
    exact ⟨⟨μ,hOS,m,hm,hc⟩⟩
  · intro h G hG
    obtain ⟨q⟩ := h G hG
    exact ⟨q.data,q.os,q.rate,q.positive,q.clustering⟩

theorem O8_iff_exactClusterEnvelope (M : YMModel.{u,v,w}) :
    ConstructiveYM4DQ M ↔ ∀ G, M.CompactSimple G → 0 < exactClusterEnvelope M G := by
  rw [constructiveYM4D_iff_classical M]
  constructor
  · intro h G hG
    exact (exactClusterEnvelope_positive M G).mpr (h G hG)
  · intro h G hG
    exact (exactClusterEnvelope_positive M G).mp (h G hG)

end ATK.ResiduoYM

#print axioms ATK.ResiduoYM.O8_iff_exactClusterEnvelope

#print axioms ATK.ResiduoYM.ClusterWitness.bounds
#print axioms ATK.ResiduoYM.O8_iff_clusterWitness
