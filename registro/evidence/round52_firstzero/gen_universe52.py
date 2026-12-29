from pathlib import Path
p=Path('round52/originals')
param=(p/'UniverseParameter.lean').read_text()
error=(p/'UniverseError.lean').read_text()
status=(p/'UniverseStatus.lean').read_text()
ledger=(p/'UniverseLedger.lean').read_text()
aggregation=(p/'UniverseAggregation.lean').read_text()
def second(s,pat): return s[s.index(pat,s.index("namespace Universe00.Core")):]
a=second(param,"structure MeasuredParameter");a=a[:a.index("namespace MeasuredParameter")]
b=second(error,"structure ErrorVector");b=b[:b.index("namespace ErrorVector")]
c=second(status,"inductive ProblemStatus");c=c[:c.index("namespace ProblemStatus")]
d=second(ledger,"structure ProblemLedger");d=d[:d.index("namespace ProblemLedger")]
s='''import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Classical
namespace Universe00.Core
'''+a+b+'''namespace ErrorVector
def dim (ev : ErrorVector) : ℕ := ev.components.length
end ErrorVector
'''+c+'''
def statusFromError (E : ErrorVector) : ProblemStatus :=
  if h : ∀ e ∈ E.components, e = 0 then ProblemStatus.proved else ProblemStatus.open

def aggregateError (weights errors : List ℝ) : ℝ :=
  100 * List.sum (List.zipWith (· * ·) weights errors)
namespace Aggregation
def validWeights (weights : List ℝ) : Prop :=
  List.sum weights = 1 ∧ ∀ w ∈ weights, 0 ≤ w ∧ w ≤ 1
end Aggregation
'''+d+'''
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
  simp [mk_repaired, statusFromError, extractErrors]

end ProblemLedger
end Universe00.Core
namespace Universe00.Problems
open Universe00.Core
'''
for n,name,ns,fields,weights in [(1040,'NavierStokesParameters','NavierStokes',['regularity','timeGlobality','initialDataCoverage'],['0.4','0.4','0.2']),(1042,'YangMillsParameters','YangMills',['latticeDiscretization','continuumLimit','axiomatization'],['0.2','0.5','0.3']),(1043,'HodgeParameters','Hodge',['algebraicDistance','generalityCoverage'],['0.6','0.4']),(1044,'RiemannParameters','Riemann',['localDeviation','globalCoverage'],['0.4','0.6']),(1267,'PoincareParameters','Poincare',['proofCompleteness'],['1.0']),(1271,'BSDParameters','BSD',['rankDiscrepancy','leadingTerm','shaControl'],['0.4','0.35','0.25'])]:
 orig=(p/f'Universe{n}.lean').read_text()
 a=orig[orig.index('structure '+name):orig.index('namespace '+ns,orig.index('structure '+name))]
 s+=a+'\nnamespace '+ns+'\n'
 ws=', '.join(weights);fs=', '.join('params.'+f for f in fields)
 s+=f'''
def weights : List ℝ := [{ws}]
theorem weights_valid : Aggregation.validWeights weights := by
  unfold Aggregation.validWeights weights
  constructor
  · norm_num
  · intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with {' | '.join('rfl' for _ in fields)} <;> norm_num

def makeLedger (params : {name}) : ProblemLedger :=
  ProblemLedger.mk_repaired "{ns}" [{fs}] weights (by rfl) weights_valid
'''
 p1=orig.index('def computeTotalError');p2=orig.index('theorem computeTotalError_correct',p1)
 s+=orig[p1:p2]+'\n'
 if n!=1267:
  original_cons={'NavierStokes':'ns','YangMills':'ym','Hodge':'hodge','Riemann':'rh','BSD':'bsd'}[ns]+'_proved_iff_zero_errors'
  cond=' ∧ '.join('params.'+f+'.error = 0' for f in fields)
  s+=f'''theorem {original_cons} (params : {name}) :
    let ledger := makeLedger params
    ledger.status = ProblemStatus.proved ↔ {cond} := by
  simp [makeLedger, ProblemLedger.mk_status_iff]
'''
 s+=f'''theorem computeTotalError_scale_correct (params : {name}) :
    (makeLedger params).totalError = 100 * computeTotalError params := by
  simp [makeLedger, ProblemLedger.mk_repaired, ProblemLedger.extractErrors, aggregateError, weights, computeTotalError]
  ring

end {ns}
'''
s+='''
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
  ring

end Poincare
end Universe00.Problems
'''
for ns,short in [('NavierStokes','ns'),('YangMills','ym'),('Hodge','hodge'),('Riemann','rh'),('BSD','bsd')]:
 s+=f'#print axioms Universe00.Problems.{ns}.{short}_proved_iff_zero_errors\n'
for ns in ['NavierStokes','YangMills','Hodge','Riemann','BSD','Poincare']:
 s+=f'#print axioms Universe00.Problems.{ns}.computeTotalError_scale_correct\n'
s+='#print axioms Universe00.Problems.Poincare.original_errors_independent_false\n#print axioms Universe00.Problems.Poincare.errors_independent_percentage\n'
Path('round52/UniverseLedger52.lean').write_text(s)
