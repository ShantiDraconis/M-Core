#!/bin/bash
# Execução única: compila só o fecho de importações dos 13 módulos (Mathlib vem do cache)
# e imprime os axiomas de cada teorema. Nenhum .olean ficou guardado de rodadas anteriores.
set -o pipefail
cd /src/atk-kernel
export LEAN_NUM_THREADS=$(nproc)
echo "AUDIT_START $(date -u +%FT%TZ) commit=${RAILWAY_GIT_COMMIT_SHA:-?}"
lean --version && lake --version || exit 1
lake exe cache get 2>&1 | tail -n 5 || exit 1
lake build ATK.BealCrossSieve ATK.CertificateCompatibility ATK.ConditionalClassification ATK.ConvergenceLedger ATK.CycleElimination ATK.DependencyClosure ATK.DependencyRanking ATK.FinalRootSystemTerminal ATK.GeneratingLaws.Composition ATK.ObstrucoesNSYM ATK.UnifiedObligations ATK.UniversalFormalism ATK.UniversalNumericTower > /tmp/build.log 2>&1
st=$?
grep -vE '^(✔|⣿|info: )' /tmp/build.log | tail -n 300
if [ $st -eq 0 ]; then echo BUILD_OK; else echo "BUILD_FAILED status=$st"; fi
lake env lean AxiomAudit13.lean 2>&1 | tee /tmp/axiom-audit-13.log
grep -q '^AUDIT_TOTAL' /tmp/axiom-audit-13.log && echo AUDIT_OK || echo AUDIT_FAILED
echo "AUDIT_END $(date -u +%FT%TZ)"
