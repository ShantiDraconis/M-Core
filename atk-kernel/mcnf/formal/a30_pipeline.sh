#!/bin/sh
set -eu
cd /app
mkdir -p /data/formal/a30
node atk-kernel/mcnf/formal/a30.mjs preflight
node atk-kernel/mcnf/formal/universal_root_scope.mjs
node atk-kernel/mcnf/formal/universal_obligations.mjs
node atk-kernel/mcnf/formal/cognitive_core.mjs
node atk-kernel/mcnf/formal/cognitive_extensions.mjs
node atk-kernel/mcnf/formal/uire.mjs
node atk-kernel/mcnf/formal/uire_classify.mjs
node atk-kernel/mcnf/formal/p07_reconcile.mjs
node atk-kernel/mcnf/formal/uire_dispatch.mjs
node atk-kernel/mcnf/formal/federation_preflight.mjs atk-kernel/mcnf/formal/public_bridge_sources.json
node atk-kernel/mcnf/formal/federated_patterns.mjs atk-kernel/mcnf/formal/public_federated_inventory.json
node atk-kernel/mcnf/formal/a30.mjs parallel &
auditor=$!
trap 'kill "$auditor" 2>/dev/null || true' EXIT
trap 'exit 143' TERM INT
sh atk-kernel/mcnf/formal/verify.sh
lean atk-kernel/mcnf/MCNF.lean
lean atk-kernel/mcnf/formal/FederatedConvergence.lean
lean atk-kernel/mcnf/formal/DiscreteExclusion.lean
node atk-kernel/mcnf/formal/proof_synthesis.mjs
(sh atk-kernel/mcnf/formal/build_library.sh && lake env lean formal/SemanticPilot.lean && lake env lean formal/A56CancellationFinal.lean && lake env lean formal/UniversalTruncation.lean && lake env lean formal/UniversalSemanticPilot.lean && lake env lean formal/F06Cancellation.lean && node atk-kernel/mcnf/formal/a56.mjs atk-kernel/mcnf/formal/a56_jobs.json && node atk-kernel/mcnf/formal/uire_checks.mjs && node atk-kernel/mcnf/formal/uire_goals.mjs && node atk-kernel/mcnf/formal/uire_resolve.mjs && sh atk-kernel/mcnf/formal/build_atk_universal.sh && (cd /app/atk-kernel; if lake env lean mcnf/ProvadoClasse.lean > /data/formal/a30/p05.log 2>&1; then echo P05_COMPILED; else echo P05_BLOCKED; tail -40 /data/formal/a30/p05.log; fi) && node atk-kernel/mcnf/formal/typed_expression_agent.mjs && node atk-kernel/mcnf/formal/implicit_terminal_agent.mjs) &
build=$!
(
 node atk-kernel/mcnf/formal/scan_inventory.mjs &&
 node atk-kernel/mcnf/formal/dependency_candidates.mjs &&
 node atk-kernel/mcnf/formal/root_review_queue.mjs &&
 node atk-kernel/mcnf/formal/cognitive_decision.mjs &&
 node atk-kernel/mcnf/formal/terminal_dispatch.mjs &&
 node atk-kernel/mcnf/guided_batch.mjs
) &
research=$!
bs=0; rs=0
wait "$build" || bs=$?
wait "$research" || rs=$?
printf 'PARALLEL_STAGE_RESULTS build=%s research=%s\n' "$bs" "$rs"
[ "$bs" -eq 0 ] && [ "$rs" -eq 0 ]
