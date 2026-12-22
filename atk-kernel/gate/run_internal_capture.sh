#!/usr/bin/env bash
set -Eeuo pipefail
cd "$(dirname "$0")/.."
echo "CAPTURE_SOURCE=${RAILWAY_GIT_COMMIT_SHA:-unknown}"
lean --version
sha256sum -c gate/PIN.sha256
lake exe cache get
lake build ATK.GramExato ATK.RHThresholdGain ATK.MordellWeilGeral ATK.NSCriterio ATK.Termos
lake env lean ATK/RHCaptureAlgebra.lean | tee /tmp/capture.log
lake env lean ATK/RHThresholdGain.lean | tee /tmp/threshold.log
lake env lean gate/BridgeTargets.lean | tee /tmp/bridges.log
printf '%s\n' ATK.RHCaptureAlgebra.quadratic_capture ATK.RHCaptureAlgebra.quadratic_capture_attained ATK.RHCaptureAlgebra.relative_capture_step ATK.RHCaptureAlgebra.finite_capture_bound >/tmp/capture.expected
printf '%s\n' ATK.RHThresholdGain.gain_iff_zero ATK.RHThresholdGain.rh_of_gain ATK.RHThresholdGain.gain_iff_dissipation >/tmp/threshold.expected
python3 gate/check_gate.py /tmp/capture.log /tmp/capture.expected
python3 gate/check_gate.py /tmp/threshold.log /tmp/threshold.expected
python3 gate/check_gate.py /tmp/bridges.log gate/expected_bridges.txt
sha256sum -c gate/PIN.sha256
echo INTERNAL_CAPTURE_AUDIT_PASS
