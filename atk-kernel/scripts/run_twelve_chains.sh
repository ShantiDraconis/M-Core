#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p audit-build
echo "SOURCE_SHA=${RAILWAY_GIT_COMMIT_SHA:-unknown}"
test -f ../universal/ROUTE_EXCLUSION_LEDGER.json
python3 -m json.tool ../universal/ROUTE_EXCLUSION_LEDGER.json > audit-build/route-ledger.json
# Internal profile: remove only GRH dependency and external library target from working copy.
python3 - <<'PY'
import re,json
from pathlib import Path
p=Path('lakefile.toml')
s=p.read_text()
s=re.sub(r'(?m)^\[\[require\]\]\nname = "GRH"\n(?:(?!\[\[).)*','',s,flags=re.S)
s=re.sub(r'(?m)^\[\[lean_lib\]\]\nname = "ATKExterno"\s*','',s)
p.write_text(s)
p=Path('lake-manifest.json')
if p.exists():
 d=json.loads(p.read_text()); d['packages']=[x for x in d['packages'] if x['name']!='GRH']; p.write_text(json.dumps(d))
PY
lake exe cache get
# One Lake scheduler owns the shared build graph; never run competing Lake writers.
export LEAN_NUM_THREADS=6
targets=()
missing=0
printf 'chain\tmodule\tstatus\n' > audit-build/twelve.tsv
for m in RiemannConcrete RHCaptureAlgebra RHEnergyAlgebra RHThresholdGain JanelasOrdemK; do
 if [[ -f "ATK/$m.lean" ]]; then targets+=("+ATK.$m"); else missing=1; printf 'RH\t%s\tMISSING\n' "$m" >> audit-build/twelve.tsv; fi
done
for m in BealUniforme BealCaixasReflexao BealParityResidual; do
 if [[ -f "ATK/$m.lean" ]]; then targets+=("+ATK.$m"); else missing=1; printf 'Beal\t%s\tMISSING\n' "$m" >> audit-build/twelve.tsv; fi
done
for m in NSCriterio NSExplosao; do
 if [[ -f "ATK/$m.lean" ]]; then targets+=("+ATK.$m"); else missing=1; printf 'NS\t%s\tMISSING\n' "$m" >> audit-build/twelve.tsv; fi
done
for m in EnunciadosOficiais; do
 if [[ -f "ATK/$m.lean" ]]; then targets+=("+ATK.$m"); else missing=1; printf 'PNP\t%s\tMISSING\n' "$m" >> audit-build/twelve.tsv; fi
done
for m in YMOsterwalderSchrader YMFidelidade; do
 if [[ -f "ATK/$m.lean" ]]; then targets+=("+ATK.$m"); else missing=1; printf 'YM\t%s\tMISSING\n' "$m" >> audit-build/twelve.tsv; fi
done
for m in MordellWeilGeral LigacaoBSD; do
 if [[ -f "ATK/$m.lean" ]]; then targets+=("+ATK.$m"); else missing=1; printf 'BSD\t%s\tMISSING\n' "$m" >> audit-build/twelve.tsv; fi
done
for m in HodgeAnalitico HodgeOficial; do
 if [[ -f "ATK/$m.lean" ]]; then targets+=("+ATK.$m"); else missing=1; printf 'Hodge\t%s\tMISSING\n' "$m" >> audit-build/twelve.tsv; fi
done
for m in UniversalNonCircularity UniversalResidualIdentity; do
 if [[ -f "ATK/$m.lean" ]]; then targets+=("+ATK.$m"); else missing=1; printf 'Universal\t%s\tMISSING\n' "$m" >> audit-build/twelve.tsv; fi
done
for m in ResidualOperations UnifiedResidualDynamics; do
 if [[ -f "ATK/$m.lean" ]]; then targets+=("+ATK.$m"); else missing=1; printf 'Entanglement\t%s\tMISSING\n' "$m" >> audit-build/twelve.tsv; fi
done
for m in Coexistence RouteExclusion ComplementaryDynamics BilateralConvergence; do
 if [[ -f "ATK/$m.lean" ]]; then targets+=("+ATK.$m"); else missing=1; printf 'Bilateral\t%s\tMISSING\n' "$m" >> audit-build/twelve.tsv; fi
done
for m in ComplementaryBounds ResidualIntervalClosure ParameterCertificate ConstructiveCoverage; do
 if [[ -f "ATK/$m.lean" ]]; then targets+=("+ATK.$m"); else missing=1; printf 'Parameters\t%s\tMISSING\n' "$m" >> audit-build/twelve.tsv; fi
done
for m in ConcreteSolutionEvidence ConcreteDissipationChain FinalRootSolutionChain FinalRootUnifiedEvidence TerminalObligationAudit; do
 if [[ -f "ATK/$m.lean" ]]; then targets+=("+ATK.$m"); else missing=1; printf 'Terminal\t%s\tMISSING\n' "$m" >> audit-build/twelve.tsv; fi
done
# Lake schedules independent dependencies concurrently and deduplicates shared imports.
set +e
python3 scripts/parallel_supervisor.py "${targets[@]}" 2>&1 | tee audit-build/parallel-build.log
rc=${PIPESTATUS[0]}
set -e
# Audit each target separately after the shared build, including independent targets
# that survived a failed dependency. No concurrent writes to Lake artifacts.
for m in RiemannConcrete RHCaptureAlgebra RHEnergyAlgebra RHThresholdGain JanelasOrdemK; do
 [[ -f "ATK/$m.lean" ]] || continue
 if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
   printf 'RH\t%s\tBUILD_OK\n' "$m" | tee -a audit-build/twelve.tsv
 else
   printf 'RH\t%s\tBUILD_FAIL\n' "$m" | tee -a audit-build/twelve.tsv
   tail -40 "audit-build/$m.log"; missing=1
 fi
done
for m in BealUniforme BealCaixasReflexao BealParityResidual; do
 [[ -f "ATK/$m.lean" ]] || continue
 if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
   printf 'Beal\t%s\tBUILD_OK\n' "$m" | tee -a audit-build/twelve.tsv
 else
   printf 'Beal\t%s\tBUILD_FAIL\n' "$m" | tee -a audit-build/twelve.tsv
   tail -40 "audit-build/$m.log"; missing=1
 fi
done
for m in NSCriterio NSExplosao; do
 [[ -f "ATK/$m.lean" ]] || continue
 if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
   printf 'NS\t%s\tBUILD_OK\n' "$m" | tee -a audit-build/twelve.tsv
 else
   printf 'NS\t%s\tBUILD_FAIL\n' "$m" | tee -a audit-build/twelve.tsv
   tail -40 "audit-build/$m.log"; missing=1
 fi
done
for m in EnunciadosOficiais; do
 [[ -f "ATK/$m.lean" ]] || continue
 if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
   printf 'PNP\t%s\tBUILD_OK\n' "$m" | tee -a audit-build/twelve.tsv
 else
   printf 'PNP\t%s\tBUILD_FAIL\n' "$m" | tee -a audit-build/twelve.tsv
   tail -40 "audit-build/$m.log"; missing=1
 fi
done
for m in YMOsterwalderSchrader YMFidelidade; do
 [[ -f "ATK/$m.lean" ]] || continue
 if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
   printf 'YM\t%s\tBUILD_OK\n' "$m" | tee -a audit-build/twelve.tsv
 else
   printf 'YM\t%s\tBUILD_FAIL\n' "$m" | tee -a audit-build/twelve.tsv
   tail -40 "audit-build/$m.log"; missing=1
 fi
done
for m in MordellWeilGeral LigacaoBSD; do
 [[ -f "ATK/$m.lean" ]] || continue
 if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
   printf 'BSD\t%s\tBUILD_OK\n' "$m" | tee -a audit-build/twelve.tsv
 else
   printf 'BSD\t%s\tBUILD_FAIL\n' "$m" | tee -a audit-build/twelve.tsv
   tail -40 "audit-build/$m.log"; missing=1
 fi
done
for m in HodgeAnalitico HodgeOficial; do
 [[ -f "ATK/$m.lean" ]] || continue
 if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
   printf 'Hodge\t%s\tBUILD_OK\n' "$m" | tee -a audit-build/twelve.tsv
 else
   printf 'Hodge\t%s\tBUILD_FAIL\n' "$m" | tee -a audit-build/twelve.tsv
   tail -40 "audit-build/$m.log"; missing=1
 fi
done
for m in UniversalNonCircularity UniversalResidualIdentity; do
 [[ -f "ATK/$m.lean" ]] || continue
 if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
   printf 'Universal\t%s\tBUILD_OK\n' "$m" | tee -a audit-build/twelve.tsv
 else
   printf 'Universal\t%s\tBUILD_FAIL\n' "$m" | tee -a audit-build/twelve.tsv
   tail -40 "audit-build/$m.log"; missing=1
 fi
done
for m in ResidualOperations UnifiedResidualDynamics; do
 [[ -f "ATK/$m.lean" ]] || continue
 if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
   printf 'Entanglement\t%s\tBUILD_OK\n' "$m" | tee -a audit-build/twelve.tsv
 else
   printf 'Entanglement\t%s\tBUILD_FAIL\n' "$m" | tee -a audit-build/twelve.tsv
   tail -40 "audit-build/$m.log"; missing=1
 fi
done
for m in Coexistence RouteExclusion ComplementaryDynamics BilateralConvergence; do
 [[ -f "ATK/$m.lean" ]] || continue
 if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
   printf 'Bilateral\t%s\tBUILD_OK\n' "$m" | tee -a audit-build/twelve.tsv
 else
   printf 'Bilateral\t%s\tBUILD_FAIL\n' "$m" | tee -a audit-build/twelve.tsv
   tail -40 "audit-build/$m.log"; missing=1
 fi
done
for m in ComplementaryBounds ResidualIntervalClosure ParameterCertificate ConstructiveCoverage; do
 [[ -f "ATK/$m.lean" ]] || continue
 if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
   printf 'Parameters\t%s\tBUILD_OK\n' "$m" | tee -a audit-build/twelve.tsv
 else
   printf 'Parameters\t%s\tBUILD_FAIL\n' "$m" | tee -a audit-build/twelve.tsv
   tail -40 "audit-build/$m.log"; missing=1
 fi
done
for m in ConcreteSolutionEvidence ConcreteDissipationChain FinalRootSolutionChain FinalRootUnifiedEvidence TerminalObligationAudit; do
 [[ -f "ATK/$m.lean" ]] || continue
 if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
   printf 'Terminal\t%s\tBUILD_OK\n' "$m" | tee -a audit-build/twelve.tsv
 else
   printf 'Terminal\t%s\tBUILD_FAIL\n' "$m" | tee -a audit-build/twelve.tsv
   tail -40 "audit-build/$m.log"; missing=1
 fi
done
cat audit-build/twelve.tsv
if [[ "$missing" == 0 ]]; then echo TWELVE_CHAIN_BUILD_PASS; fi
exit "$missing"
