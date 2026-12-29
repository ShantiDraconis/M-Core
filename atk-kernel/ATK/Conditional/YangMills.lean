import Mathlib.Data.EReal.Basic

/-!
# Condicional — Yang–Mills e gap de massa

A Mathlib não tem teoria quântica de campos construtiva; o enunciado é relativo a um
`YMModel` (fidelidade: PARAMÉTRICA).

Forma condicional:

  `OSReconstruction M → ConstructiveYM4D M → ClayYM M`

* `OSReconstruction` (PONTE; Osterwalder–Schrader 1973/75 + teoria espectral):
  medida euclidiana com axiomas OS ⇒ teoria de Wightman; decaimento exponencial das
  correlações com taxa m ⇒ gap ≥ m.
* `ConstructiveYM4D` (ABERTA): para todo G compacto simples, construir a medida
  euclidiana de Yang–Mills em ℝ⁴ com os axiomas OS e clustering exponencial de taxa m > 0.
  O terminal `B60ConcretePhysicalAdapter` do `m-core-yang-mills` mira aqui.
-/

namespace ATK.Conditional.YangMills

universe u v w

/-- Interface do problema. -/
structure YMModel where
  Group : Type u
  CompactSimple : Group → Prop
  /-- candidatos a medida euclidiana em ℝ⁴ -/
  Euclidean : Type v
  /-- axiomas OS + é o limite contínuo de Yang–Mills com grupo G -/
  OSAxioms : Group → Euclidean → Prop
  /-- correlações decaem como e^{-m|x|} -/
  ClusterRate : Euclidean → ℝ → Prop
  /-- teorias quânticas (Wightman) em ℝ⁴ -/
  Quantum : Type w
  reconstruct : Euclidean → Quantum
  IsQuantumYM : Group → Quantum → Prop
  /-- espectro do Hamiltoniano ⊆ {0} ∪ [Δ, ∞) -/
  GapAtLeast : Quantum → ℝ → Prop

open Set

/-- Positive extended supremum of the actual finite real admissible rates.
The inserted zero is an order-theoretic baseline: it is not an admissible model. -/
noncomputable def admissibleMargin (P : ℝ → Prop) : EReal :=
  sSup (insert 0 {x | ∃ r : ℝ, P r ∧ x = (r : EReal)})

theorem admissibleMargin_nonneg (P : ℝ → Prop) : 0 ≤ admissibleMargin P :=
  le_sSup (mem_insert _ _)

theorem admissibleMargin_pos_iff (P : ℝ → Prop) :
    0 < admissibleMargin P ↔ ∃ r : ℝ, 0 < r ∧ P r := by
  constructor
  · intro h
    by_contra hn
    have hle : admissibleMargin P ≤ 0 := by
      apply sSup_le
      intro x hx
      rcases mem_insert_iff.mp hx with rfl | ⟨r, hr, rfl⟩
      · exact le_rfl
      · apply EReal.coe_le_coe_iff.mpr
        by_contra! hpos
        exact hn ⟨r, hpos, hr⟩
    exact (not_lt_of_ge hle) h
  · rintro ⟨r, hp, hr⟩
    exact (EReal.coe_lt_coe_iff.mpr hp).trans_le
      (le_sSup (mem_insert_of_mem _ ⟨r, hr, rfl⟩))

/-- Classical model-level target, retained verbatim for exact migration. -/
def ClayYM (M : YMModel.{u, v, w}) : Prop :=
  ∀ G, M.CompactSimple G → ∃ T, M.IsQuantumYM G T ∧ ∃ Δ : ℝ, 0 < Δ ∧ M.GapAtLeast T Δ

/-- Supremum of all model-admissible physical gaps: quantum-model fidelity remains
an independent requirement represented by `IsQuantumYM`. -/
noncomputable def physicalGapMargin (M : YMModel.{u, v, w}) (G : M.Group) : EReal :=
  admissibleMargin fun Δ => ∃ T, M.IsQuantumYM G T ∧ M.GapAtLeast T Δ

theorem physicalGapMargin_pos_iff (M : YMModel.{u, v, w}) (G : M.Group) :
    0 < physicalGapMargin M G ↔
      ∃ T, M.IsQuantumYM G T ∧ ∃ Δ : ℝ, 0 < Δ ∧ M.GapAtLeast T Δ := by
  rw [physicalGapMargin, admissibleMargin_pos_iff]
  constructor
  · rintro ⟨Δ, hp, T, hT, hg⟩
    exact ⟨T, hT, Δ, hp, hg⟩
  · rintro ⟨T, hT, Δ, hp, hg⟩
    exact ⟨Δ, hp, T, hT, hg⟩

/-- Exact numerical form of the original model-level Clay target. -/
def ClayYMQ (M : YMModel.{u, v, w}) : Prop :=
  ∀ G, M.CompactSimple G → 0 < physicalGapMargin M G

theorem clayYM_iff_classical (M : YMModel.{u, v, w}) :
    ClayYMQ M ↔ ClayYM M := by
  constructor
  · intro h G hG
    exact (physicalGapMargin_pos_iff M G).mp (h G hG)
  · intro h G hG
    exact (physicalGapMargin_pos_iff M G).mpr (h G hG)

/-- PONTE: reconstrução de Osterwalder–Schrader. -/
def OSReconstruction (M : YMModel.{u, v, w}) : Prop :=
  ∀ G μ, M.OSAxioms G μ →
    M.IsQuantumYM G (M.reconstruct μ) ∧ ∀ m, M.ClusterRate μ m → M.GapAtLeast (M.reconstruct μ) m

/-- Original constructive target, preserved verbatim. -/
def ConstructiveYM4D (M : YMModel.{u, v, w}) : Prop :=
  ∀ G, M.CompactSimple G → ∃ μ, M.OSAxioms G μ ∧ ∃ m : ℝ, 0 < m ∧ M.ClusterRate μ m

/-- Supremum of real Euclidean cluster rates admitted by the original OS model. -/
noncomputable def clusterRateMargin (M : YMModel.{u, v, w}) (G : M.Group) : EReal :=
  admissibleMargin fun m => ∃ μ, M.OSAxioms G μ ∧ M.ClusterRate μ m

theorem clusterRateMargin_pos_iff (M : YMModel.{u, v, w}) (G : M.Group) :
    0 < clusterRateMargin M G ↔
      ∃ μ, M.OSAxioms G μ ∧ ∃ m : ℝ, 0 < m ∧ M.ClusterRate μ m := by
  rw [clusterRateMargin, admissibleMargin_pos_iff]
  constructor
  · rintro ⟨m, hp, μ, hOS, hc⟩
    exact ⟨μ, hOS, m, hp, hc⟩
  · rintro ⟨μ, hOS, m, hp, hc⟩
    exact ⟨m, hp, μ, hOS, hc⟩

/-- Exact numerical form of the open constructive 4D producer. -/
def ConstructiveYM4DQ (M : YMModel.{u, v, w}) : Prop :=
  ∀ G, M.CompactSimple G → 0 < clusterRateMargin M G

theorem constructiveYM4D_iff_classical (M : YMModel.{u, v, w}) :
    ConstructiveYM4DQ M ↔ ConstructiveYM4D M := by
  constructor
  · intro h G hG
    exact (clusterRateMargin_pos_iff M G).mp (h G hG)
  · intro h G hG
    exact (clusterRateMargin_pos_iff M G).mpr (h G hG)

/-- OS transports the entire extended admissible range, including unbounded rates. -/
theorem clusterRateMargin_le_physicalGapMargin {M : YMModel.{u, v, w}}
    (hBridge : OSReconstruction M) (G : M.Group) :
    clusterRateMargin M G ≤ physicalGapMargin M G := by
  unfold clusterRateMargin physicalGapMargin admissibleMargin
  apply sSup_le
  intro x hx
  apply le_sSup
  rcases mem_insert_iff.mp hx with rfl | ⟨m, ⟨μ, hOS, hC⟩, rfl⟩
  · exact mem_insert _ _
  · obtain ⟨hQ, hgap⟩ := hBridge G μ hOS
    exact mem_insert_of_mem _ ⟨m, ⟨M.reconstruct μ, hQ, hgap m hC⟩, rfl⟩

/-- **Condicional Yang–Mills.** -/
theorem ym_conditional {M : YMModel.{u, v, w}}
    (hBridge : OSReconstruction M) (hOpen : ConstructiveYM4D M) : ClayYM M := by
  intro G hG
  obtain ⟨μ, hOS, m, hm, hc⟩ := hOpen G hG
  obtain ⟨hQ, hgap⟩ := hBridge G μ hOS
  exact ⟨M.reconstruct μ, hQ, m, hm, hgap m hc⟩

/-- **Condicional Yang–Mills.** -/
theorem ym_conditionalQ {M : YMModel.{u, v, w}}
    (hBridge : OSReconstruction M) (hOpen : ConstructiveYM4DQ M) : ClayYMQ M := by
  intro G hG
  exact (hOpen G hG).trans_le (clusterRateMargin_le_physicalGapMargin hBridge G)

end ATK.Conditional.YangMills

#print axioms ATK.Conditional.YangMills.ym_conditional

#print axioms ATK.Conditional.YangMills.clayYM_iff_classical
#print axioms ATK.Conditional.YangMills.constructiveYM4D_iff_classical
#print axioms ATK.Conditional.YangMills.clusterRateMargin_le_physicalGapMargin
