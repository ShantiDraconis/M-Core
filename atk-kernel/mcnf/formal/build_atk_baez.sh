#!/bin/sh
set -eu
cd /app/atk-kernel
mkdir -p /data/formal/atk
export LEAN_NUM_THREADS=2
lean --version
if [ ! -f lake-manifest.json ]; then lake update; fi
lake exe cache get
lake build ATK.BaezDuarteBridge > /data/formal/atk/baez-build.log 2>&1 || { tail -80 /data/formal/atk/baez-build.log; exit 1; }
tail -10 /data/formal/atk/baez-build.log
cat > /data/formal/atk/BaezAudit.lean <<'EOF'
import ATK.BaezDuarteBridge
open Filter Topology
open ATK.Conditional.Riemann ATK.RiemannConcrete
theorem audited_bridge : Tendsto DN atTop (𝓝 0) → RiemannHypothesis :=
  ATK.BaezDuarteBridge.baezDuarteCriterion
#print axioms audited_bridge
EOF
lake env lean /data/formal/atk/BaezAudit.lean > /data/formal/atk/baez-audit.log 2>&1 || { cat /data/formal/atk/baez-audit.log; exit 1; }
cat /data/formal/atk/baez-audit.log
grep -Fx "'audited_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]" /data/formal/atk/baez-audit.log
echo BAEZ_CONDITIONAL_BRIDGE_VERIFIED_O1_OPEN
