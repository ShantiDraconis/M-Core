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
printf 'chain\tmodule\tstatus\n' > audit-build/twelve.tsv
failed=0
run() {
 local chain="$1"; shift
 for m in "$@"; do
   if [[ ! -f "ATK/$m.lean" ]]; then
     printf '%s\t%s\tMISSING\n' "$chain" "$m" | tee -a audit-build/twelve.tsv
     failed=1; continue
   fi
   if lake build "+ATK.$m" > "audit-build/$m.log" 2>&1; then
     printf '%s\t%s\tBUILD_OK\n' "$chain" "$m" | tee -a audit-build/twelve.tsv
   else
     printf '%s\t%s\tBUILD_FAIL\n' "$chain" "$m" | tee -a audit-build/twelve.tsv
     tail -40 "audit-build/$m.log"
     failed=1
   fi
 done
}
run RH RiemannConcrete RHCaptureAlgebra RHEnergyAlgebra RHThresholdGain JanelasOrdemK
run Beal BealUniforme BealCaixasReflexao BealParityResidual
run NS NSCriterio NSExplosao
run PNP EnunciadosOficiais
run YM YMOsterwalderSchrader YMFidelidade
run BSD MordellWeilGeral LigacaoBSD
run Hodge HodgeAnalitico HodgeOficial
run Universal UniversalNonCircularity UniversalResidualIdentity
run Entanglement ResidualOperations UnifiedResidualDynamics
run Bilateral Coexistence RouteExclusion ComplementaryDynamics BilateralConvergence
run Parameters ComplementaryBounds ResidualIntervalClosure ParameterCertificate ConstructiveCoverage
run Terminal ConcreteSolutionEvidence ConcreteDissipationChain FinalRootSolutionChain FinalRootUnifiedEvidence TerminalObligationAudit
cat audit-build/twelve.tsv
if [[ "$failed" == 0 ]]; then echo TWELVE_CHAIN_BUILD_PASS; fi
exit "$failed"
