#!/bin/sh
# Diagnostic only: individual compiler exit codes, no certificate issued.
set -u
cd "$(dirname "$0")"
mkdir -p .lake/build/lib/lean
export LEAN_PATH="$PWD/.lake/build/lib/lean"
failed=0
for module in Coexistence ExactTruncation NumericTransport ContextualEquality ExpandedEquality ExtendedLogic LogicExpressions Rosetta RosettaTransport FinalClosure OrionUCIF RootVector Interface_ExactTruncation Interface_NumericTransport Interface_ContextualEquality Interface_ExpandedEquality Interface_ExtendedLogic Interface_LogicExpressions Interface_Rosetta Interface_RosettaTransport Interface_FinalClosure Interface_OrionUCIF Interface_RootVector Interface_ShantiDraconis AxiomAudit; do
  printf '\n=== MODULE %s ===\n' "$module"
  if lean -o ".lake/build/lib/lean/$module.olean" "$module.lean"; then
    printf 'MODULE_PASS %s\n' "$module"
  else
    printf 'MODULE_FAIL %s\n' "$module"
    failed=1
  fi
done
printf '\nDIAGNOSTIC_EXIT=%s\n' "$failed"
exit "$failed"
