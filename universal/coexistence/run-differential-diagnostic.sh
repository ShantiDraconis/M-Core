#!/bin/sh
# Diagnostic only: a deployed container is not a mathematical certificate.
set -u
cd /app
report() {
  echo "BEGIN_STAGE $1"
  name="$1"; shift
  "$@" > "/tmp/$name.log" 2>&1
  rc=$?
  cat "/tmp/$name.log"
  echo "END_STAGE $name exit=$rc"
  return "$rc"
}
report toolchain lean --version || exit 11
report lake lake --version || exit 12
sed -i 's/`PiStructural, //g' lakefile.lean
report compile lake build || exit 21
report axioms lake env lean PiDifferentialOnlyAudit.lean || exit 31
test "$(grep -Ec 'does not depend on any axioms|depends on axioms:' /tmp/axioms.log)" -eq 10 || exit 32
if grep -E 'sorryAx|declaration uses .sorry.' /tmp/axioms.log; then exit 33; fi
awk '/depends on axioms:/{s=$0; sub(/^.*depends on axioms: *\[/,"",s); sub(/\].*$/,"",s); n=split(s,a,","); for(i=1;i<=n;i++){gsub(/^[ \t]+|[ \t]+$/,"",a[i]); if(a[i]!="propext" && a[i]!="Classical.choice" && a[i]!="Quot.sound") exit 1}}' /tmp/axioms.log || exit 34
echo PI_DIFFERENTIAL_DIAGNOSTIC_PASS
