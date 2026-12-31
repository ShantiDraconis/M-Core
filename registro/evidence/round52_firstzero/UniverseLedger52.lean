import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Universe00.Core
structure MeasuredParameter (α : Type) where
  /-- The value of the parameter -/
  value : α
  /-- The epistemic error associated with this parameter -/
  error : ℝ
  /-- Proof that error is in valid range [0,1] -/
  valid : 0 ≤ error ∧ error ≤ 1

structure ErrorVector where
  /-- The list of error components -/
  components : List ℝ
  /-- Proof that each component is in [0,1] -/
  valid : ∀ e ∈ components, 0 ≤ e ∧ e ≤ 1

namespace ErrorVector
def dim (ev : ErrorVector) : ℕ := ev.components.length
end ErrorVector
inductive ProblemStatus
  | proved    -- All errors are zero
  | refuted   -- Positive error with proven lower bound
  | open      -- Positive error, reduction possible
  deriving Repr, DecidableEq


def statusFromError (E : ErrorVector) : ProblemStatus :=
  by
    classical
    exact if h : ∀ e ∈ E.components, e = 0 then ProblemStatus.proved else ProblemStatus.open

def aggregateError (weights errors : List ℝ) : ℝ :=
  100 * List.sum (List.zipWith (· * ·) weights errors)
namespace Aggregation
def validWeights (weights : List ℝ) : Prop :=
  List.sum weights = 1 ∧ ∀ w ∈ weights, 0 ≤ w ∧ w ≤ 1
end Aggregation
structure ProblemLedger where
  /-- Name of the mathematical problem -/
  name : String
  /-- List of measured parameters defining the problem -/
  parameters : List (MeasuredParameter ℝ)
  /-- Weights for aggregating parameter errors -/
  weights : List ℝ
  /-- The error vector (must match parameters) -/
  errorVector : ErrorVector
  /-- Total aggregated error as percentage [0,100] -/
  totalError : ℝ
  /-- Current status of the problem -/
  status : ProblemStatus
  /-- Proof of consistency: dimensions match -/
  dim_match : parameters.length = errorVector.dim ∧ 
              errorVector.dim = weights.length
  /-- Proof of consistency: weights are valid -/
  weights_valid : Aggregation.validWeights weights
  /-- Proof of consistency: total error matches aggregation -/
  total_correct : totalError = aggregateError weights errorVector.components
  /-- Proof of consistency: status matches error vector -/
  status_correct : status = statusFromError errorVector


namespace ProblemLedger
def extractErrors (params : List (MeasuredParameter ℝ)) : List ℝ := params.map (fun p => p.error)
theorem parameters_errors_in_bounds (params : List (MeasuredParameter ℝ)) :
    ∀ e ∈ extractErrors params, 0 ≤ e ∧ e ≤ 1 := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  exact p.valid

def mk_repaired (name : String) (params : List (MeasuredParameter ℝ)) (weights : List ℝ)
    (hdim : params.length = weights.length) (hw : Aggregation.validWeights weights) : ProblemLedger :=
  let ev : ErrorVector := ⟨extractErrors params, parameters_errors_in_bounds params⟩
  { name := name
    parameters := params
    weights := weights
    errorVector := ev
    totalError := aggregateError weights ev.components
    status := statusFromError ev
    dim_match := by simpa [ev, ErrorVector.dim, extractErrors] using hdim
    weights_valid := hw
    total_correct := rfl
    status_correct := rfl }

theorem mk_status_iff (name : String) (ps : List (MeasuredParameter ℝ)) (ws : List ℝ)
    (hd : ps.length = ws.length) (hw : Aggregation.validWeights ws) :
    (mk_repaired name ps ws hd hw).status = ProblemStatus.proved ↔ ∀ p ∈ ps, p.error = 0 := by
  classical
  have hmap : (∀ e ∈ extractErrors ps, e = 0) ↔ ∀ p ∈ ps, p.error = 0 := by
    constructor
    · intro h p hp
      exact h _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    · intro h e he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact h p hp
  rw [← hmap]
  simp only [mk_repaired, statusFromError]
  split <;> simp_all

end ProblemLedger
end Universe00.Core
namespace Universe00.Problems
open Universe00.Core
structure NavierStokesParameters where
  /-- Regularity: Can we bound all derivatives uniformly? -/
  regularity : MeasuredParameter ℝ
  /-- Time-globality: Can we extend solutions to all t ∈ [0,∞)? -/
  timeGlobality : MeasuredParameter ℝ
  /-- Initial-data coverage: What fraction of smooth initial data is covered? -/
  initialDataCoverage : MeasuredParameter ℝ


namespace NavierStokes

def weights : List ℝ := [0.4, 0.4, 0.2]
theorem weights_valid : Aggregation.validWeights weights := by
  unfold Aggregation.validWeights weights
  constructor
  · norm_num
  · intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> norm_num

def makeLedger (params : NavierStokesParameters) : ProblemLedger :=
  ProblemLedger.mk_repaired "NavierStokes" [params.regularity, params.timeGlobality, params.initialDataCoverage] weights (by rfl) weights_valid
def computeTotalError (params : NavierStokesParameters) : ℝ :=
  (0.4 * params.regularity.error) + 
  (0.4 * params.timeGlobality.error) + 
  (0.2 * params.initialDataCoverage.error)


theorem ns_proved_iff_zero_errors (params : NavierStokesParameters) :
    let ledger := makeLedger params
    ledger.status = ProblemStatus.proved ↔ params.regularity.error = 0 ∧ params.timeGlobality.error = 0 ∧ params.initialDataCoverage.error = 0 := by
  simpa [makeLedger] using (ProblemLedger.mk_status_iff "NavierStokes" [params.regularity, params.timeGlobality, params.initialDataCoverage] weights (by norm_num [weights]) weights_valid)
theorem computeTotalError_scale_correct (params : NavierStokesParameters) :
    (makeLedger params).totalError = 100 * computeTotalError params := by
  simp [makeLedger, ProblemLedger.mk_repaired, ProblemLedger.extractErrors, aggregateError, weights, computeTotalError] <;> ring

end NavierStokes
structure YangMillsParameters where
  /-- Lattice discretization: How well does lattice theory approximate continuum? -/
  latticeDiscretization : MeasuredParameter ℝ
  /-- Continuum limit: Can we rigorously take the limit? -/
  continuumLimit : MeasuredParameter ℝ
  /-- Axiomatization: Do we have a complete rigorous framework? -/
  axiomatization : MeasuredParameter ℝ


namespace YangMills

def weights : List ℝ := [0.2, 0.5, 0.3]
theorem weights_valid : Aggregation.validWeights weights := by
  unfold Aggregation.validWeights weights
  constructor
  · norm_num
  · intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> norm_num

def makeLedger (params : YangMillsParameters) : ProblemLedger :=
  ProblemLedger.mk_repaired "YangMills" [params.latticeDiscretization, params.continuumLimit, params.axiomatization] weights (by rfl) weights_valid
def computeTotalError (params : YangMillsParameters) : ℝ :=
  (0.2 * params.latticeDiscretization.error) + 
  (0.5 * params.continuumLimit.error) + 
  (0.3 * params.axiomatization.error)


theorem ym_proved_iff_zero_errors (params : YangMillsParameters) :
    let ledger := makeLedger params
    ledger.status = ProblemStatus.proved ↔ params.latticeDiscretization.error = 0 ∧ params.continuumLimit.error = 0 ∧ params.axiomatization.error = 0 := by
  simpa [makeLedger] using (ProblemLedger.mk_status_iff "YangMills" [params.latticeDiscretization, params.continuumLimit, params.axiomatization] weights (by norm_num [weights]) weights_valid)
theorem computeTotalError_scale_correct (params : YangMillsParameters) :
    (makeLedger params).totalError = 100 * computeTotalError params := by
  simp [makeLedger, ProblemLedger.mk_repaired, ProblemLedger.extractErrors, aggregateError, weights, computeTotalError] <;> ring

end YangMills
structure HodgeParameters where
  /-- Algebraic distance: How close are Hodge classes to being algebraic? -/
  algebraicDistance : MeasuredParameter ℝ
  /-- Generality coverage: What fraction of varieties is covered by known results? -/
  generalityCoverage : MeasuredParameter ℝ


namespace Hodge

def weights : List ℝ := [0.6, 0.4]
theorem weights_valid : Aggregation.validWeights weights := by
  unfold Aggregation.validWeights weights
  constructor
  · norm_num
  · intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> norm_num

def makeLedger (params : HodgeParameters) : ProblemLedger :=
  ProblemLedger.mk_repaired "Hodge" [params.algebraicDistance, params.generalityCoverage] weights (by rfl) weights_valid
def computeTotalError (params : HodgeParameters) : ℝ :=
  (0.6 * params.algebraicDistance.error) + 
  (0.4 * params.generalityCoverage.error)


theorem hodge_proved_iff_zero_errors (params : HodgeParameters) :
    let ledger := makeLedger params
    ledger.status = ProblemStatus.proved ↔ params.algebraicDistance.error = 0 ∧ params.generalityCoverage.error = 0 := by
  simpa [makeLedger] using (ProblemLedger.mk_status_iff "Hodge" [params.algebraicDistance, params.generalityCoverage] weights (by norm_num [weights]) weights_valid)
theorem computeTotalError_scale_correct (params : HodgeParameters) :
    (makeLedger params).totalError = 100 * computeTotalError params := by
  simp [makeLedger, ProblemLedger.mk_repaired, ProblemLedger.extractErrors, aggregateError, weights, computeTotalError] <;> ring

end Hodge
structure RiemannParameters where
  /-- Local deviation: maximum |Re(ρ) - 1/2| for checked zeros ρ -/
  localDeviation : MeasuredParameter ℝ
  /-- Global coverage: fraction of all zeros that remain unchecked -/
  globalCoverage : MeasuredParameter ℝ


namespace Riemann

def weights : List ℝ := [0.4, 0.6]
theorem weights_valid : Aggregation.validWeights weights := by
  unfold Aggregation.validWeights weights
  constructor
  · norm_num
  · intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> norm_num

def makeLedger (params : RiemannParameters) : ProblemLedger :=
  ProblemLedger.mk_repaired "Riemann" [params.localDeviation, params.globalCoverage] weights (by rfl) weights_valid
def computeTotalError (params : RiemannParameters) : ℝ :=
  (0.4 * params.localDeviation.error) + 
  (0.6 * params.globalCoverage.error)


theorem rh_proved_iff_zero_errors (params : RiemannParameters) :
    let ledger := makeLedger params
    ledger.status = ProblemStatus.proved ↔ params.localDeviation.error = 0 ∧ params.globalCoverage.error = 0 := by
  simpa [makeLedger] using (ProblemLedger.mk_status_iff "Riemann" [params.localDeviation, params.globalCoverage] weights (by norm_num [weights]) weights_valid)
theorem computeTotalError_scale_correct (params : RiemannParameters) :
    (makeLedger params).totalError = 100 * computeTotalError params := by
  simp [makeLedger, ProblemLedger.mk_repaired, ProblemLedger.extractErrors, aggregateError, weights, computeTotalError] <;> ring

end Riemann
structure PoincareParameters where
  /-- Proof completeness: The proof has been verified -/
  proofCompleteness : MeasuredParameter ℝ


namespace Poincare

def weights : List ℝ := [1.0]
theorem weights_valid : Aggregation.validWeights weights := by
  unfold Aggregation.validWeights weights
  constructor
  · norm_num
  · intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl <;> norm_num

def makeLedger (params : PoincareParameters) : ProblemLedger :=
  ProblemLedger.mk_repaired "Poincare" [params.proofCompleteness] weights (by rfl) weights_valid
def computeTotalError (params : PoincareParameters) : ℝ :=
  1.0 * params.proofCompleteness.error


theorem computeTotalError_scale_correct (params : PoincareParameters) :
    (makeLedger params).totalError = 100 * computeTotalError params := by
  simp [makeLedger, ProblemLedger.mk_repaired, ProblemLedger.extractErrors, aggregateError, weights, computeTotalError] <;> ring

end Poincare
structure BSDParameters where
  /-- Rank discrepancy: Does rank(E) = ord_{s=1} L(E,s)? -/
  rankDiscrepancy : MeasuredParameter ℝ
  /-- Leading-term: Is the BSD formula for L*(E,1) correct? -/
  leadingTerm : MeasuredParameter ℝ
  /-- Sha control: Is Sha(E) finite and computable? -/
  shaControl : MeasuredParameter ℝ


namespace BSD

def weights : List ℝ := [0.4, 0.35, 0.25]
theorem weights_valid : Aggregation.validWeights weights := by
  unfold Aggregation.validWeights weights
  constructor
  · norm_num
  · intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> norm_num

def makeLedger (params : BSDParameters) : ProblemLedger :=
  ProblemLedger.mk_repaired "BSD" [params.rankDiscrepancy, params.leadingTerm, params.shaControl] weights (by rfl) weights_valid
def computeTotalError (params : BSDParameters) : ℝ :=
  (0.4 * params.rankDiscrepancy.error) + 
  (0.35 * params.leadingTerm.error) + 
  (0.25 * params.shaControl.error)


theorem bsd_proved_iff_zero_errors (params : BSDParameters) :
    let ledger := makeLedger params
    ledger.status = ProblemStatus.proved ↔ params.rankDiscrepancy.error = 0 ∧ params.leadingTerm.error = 0 ∧ params.shaControl.error = 0 := by
  simpa [makeLedger] using (ProblemLedger.mk_status_iff "BSD" [params.rankDiscrepancy, params.leadingTerm, params.shaControl] weights (by norm_num [weights]) weights_valid)
theorem computeTotalError_scale_correct (params : BSDParameters) :
    (makeLedger params).totalError = 100 * computeTotalError params := by
  simp [makeLedger, ProblemLedger.mk_repaired, ProblemLedger.extractErrors, aggregateError, weights, computeTotalError] <;> ring

end BSD

namespace Poincare
theorem original_errors_independent_false :
  ¬ ∀ params1 params2 : PoincareParameters,
      (makeLedger params1).totalError - (makeLedger params2).totalError =
        1.0 * (params1.proofCompleteness.error - params2.proofCompleteness.error) := by
  intro h
  let p : PoincareParameters := ⟨⟨0,1,by norm_num⟩⟩
  let q : PoincareParameters := ⟨⟨0,0,by norm_num⟩⟩
  have hh := h p q
  rw [computeTotalError_scale_correct, computeTotalError_scale_correct] at hh
  norm_num [p,q,computeTotalError] at hh

theorem errors_independent_percentage (p q : PoincareParameters) :
    (makeLedger p).totalError - (makeLedger q).totalError =
      100 * (p.proofCompleteness.error - q.proofCompleteness.error) := by
  rw [computeTotalError_scale_correct, computeTotalError_scale_correct]
  unfold computeTotalError
  have h : (1.0 : ℝ) = 1 := by norm_num
  rw [h,one_mul,one_mul,mul_sub]

end Poincare
end Universe00.Problems
#print axioms Universe00.Problems.NavierStokes.ns_proved_iff_zero_errors
#print axioms Universe00.Problems.YangMills.ym_proved_iff_zero_errors
#print axioms Universe00.Problems.Hodge.hodge_proved_iff_zero_errors
#print axioms Universe00.Problems.Riemann.rh_proved_iff_zero_errors
#print axioms Universe00.Problems.BSD.bsd_proved_iff_zero_errors
#print axioms Universe00.Problems.NavierStokes.computeTotalError_scale_correct
#print axioms Universe00.Problems.YangMills.computeTotalError_scale_correct
#print axioms Universe00.Problems.Hodge.computeTotalError_scale_correct
#print axioms Universe00.Problems.Riemann.computeTotalError_scale_correct
#print axioms Universe00.Problems.BSD.computeTotalError_scale_correct
#print axioms Universe00.Problems.Poincare.computeTotalError_scale_correct
#print axioms Universe00.Problems.Poincare.original_errors_independent_false
#print axioms Universe00.Problems.Poincare.errors_independent_percentage
