#!/usr/bin/env bash
set -euo pipefail

ROOT="${1:-.}"
cd "$ROOT"

lake env lean LeanAuditKit/ProducerCertificate.lean
out="$(lake env lean LeanAuditKit/ProducerAudit.lean 2>&1)"
printf '%s
' "$out"

if printf '%s
' "$out" | grep -Eq 'sorryAx|depends on axioms:'; then
  echo "PRODUCER_CERT: RED | unexpected axiom dependency"
  exit 1
fi

echo "PRODUCER_CERT: GREEN | certificate requires producer term"
echo "EX_FALSO_REGRESSION: GREEN | False cannot be certified without inhabitant"
