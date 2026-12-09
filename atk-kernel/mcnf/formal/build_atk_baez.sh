#!/bin/sh
set -eu
retry() {
  attempt=1
  until "$@"; do
    [ "$attempt" -lt 3 ] || return 1
    echo "RETRY attempt=$attempt command=$*"
    attempt=$((attempt+1))
    sleep 10
  done
}

cd /app/atk-kernel
mkdir -p /data/formal/atk
export LEAN_NUM_THREADS=2
lean --version
if [ ! -f lake-manifest.json ]; then retry lake update; fi
retry lake exe cache get
lake build ATK.BaezDuarteBridge ATK.GramBaezDuarte ATK.GramExato ATK.ErrosGram ATK.LeisDeGanho > /data/formal/atk/baez-build.log 2>&1 || { tail -80 /data/formal/atk/baez-build.log; exit 1; }
tail -10 /data/formal/atk/baez-build.log
cat > /data/formal/atk/BaezAudit.lean <<'EOF'
import ATK.BaezDuarteBridge
import ATK.GramExato
import ATK.ErrosGram
open Filter Topology
open ATK.Conditional.Riemann ATK.RiemannConcrete
theorem audited_bridge : Tendsto DN atTop (𝓝 0) → RiemannHypothesis :=
  ATK.BaezDuarteBridge.baezDuarteCriterion
#print axioms audited_bridge
#print axioms ATK.GramBaezDuarte.gram_posDef
#print axioms ATK.GramBaezDuarte.DN_eq_gram
#print axioms ATK.GramBaezDuarte.DN_attained
#print axioms ATK.GramExato.DN_um
#print axioms ATK.GramExato.cauda
#print axioms ATK.GramExato.ganho_estrito_nao_basta
EOF
lake env lean /data/formal/atk/BaezAudit.lean > /data/formal/atk/baez-audit.log 2>&1 || { cat /data/formal/atk/baez-audit.log; exit 1; }
cat /data/formal/atk/baez-audit.log
grep -Fx "'audited_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]" /data/formal/atk/baez-audit.log
if grep -E 'sorryAx|error:|warning:' /data/formal/atk/baez-audit.log; then exit 1; fi
echo BAEZ_AND_GRAM_AUDIT_COMPLETED_O1_OPEN

lake build ATK.Reformulacoes
cat > /data/formal/atk/UniversalCertificateEndpoint.lean <<'EOF'
import ATK.Reformulacoes

namespace MCore.RH.UniversalCertificateEndpoint

def UniversalCertificates : Prop :=
  ∀ j : ℕ, ∃ N : ℕ, ∃ c : Fin N → ℝ,
    ATK.Conditional.Riemann.residualSq N c ≤ (1 / 2 : ℝ) ^ j

theorem endpoint_iff : RiemannHypothesis ↔ UniversalCertificates :=
  ATK.Reformulacoes.rh_iff_certificados

theorem terminal (h : UniversalCertificates) : RiemannHypothesis :=
  endpoint_iff.mpr h

end MCore.RH.UniversalCertificateEndpoint

#print axioms MCore.RH.UniversalCertificateEndpoint.terminal

-- OPEN: construct UniversalCertificates without assuming RH.
-- Requires original ATK build environment; not compiled in this publication.

EOF
lake env lean /data/formal/atk/UniversalCertificateEndpoint.lean > /data/formal/atk/universal-audit.log 2>&1 || { cat /data/formal/atk/universal-audit.log; exit 1; }
cat /data/formal/atk/universal-audit.log
if grep -E 'sorryAx|error:|warning:' /data/formal/atk/universal-audit.log; then exit 1; fi
echo UNIVERSAL_CERTIFICATE_TRANSPORT_CHECKED_PRODUCER_OPEN


node /app/atk-kernel/mcnf/formal/terminal_search.mjs

cd /app/atk-kernel
lake build ATK.LeisDeGanho ATK.BealCompleto ATK.BSDRefinada ATK.AtaqueNS ATK.AtaquePvsNP ATK.HodgeOficial ATK.Conditional.YangMills ATK.ClosedMath
node /app/atk-kernel/mcnf/formal/a55_target_probes.mjs

lake env lean mcnf/formal/A55TransportAudit.lean
