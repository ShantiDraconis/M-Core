#!/usr/bin/env bash
# Low-cost negative controls with mock `lean`/`lake` (no Lean, no Mathlib, no network).
#
# 1. scripts/kernel_gate_pinned.sh, exact bytes from this checkout: a failure must exit non-zero
#    and leave no REPRODUCTION_BUILD_PASSED marker.
# 2. atk-kernel/gate/run_targets.sh: a failure must exit non-zero and leave no certificate.
#
# Every case runs in a fresh git fixture from mktemp -d; nothing is removed.
# This tests control flow only. It is not kernel evidence.
set -u
REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-mock.XXXXXX")"
BIN="$WORK/bin"
mkdir -p "$BIN"

cat >"$BIN/lean" <<'EOF'
#!/usr/bin/env bash
case "$1" in
  --version) echo "Lean (version 4.35.0, mock)";;
  *TypeError.lean)
    if [ "${MOCK_LEAN_BROKEN:-}" = 1 ]; then echo "'gate_selftest_false' depends on axioms: [propext]"; exit 0; fi
    echo "TypeError.lean:2:47: error: type mismatch"; exit 1;;
  *UsesSorry.lean) echo "warning: declaration uses 'sorry'"; echo "'gate_selftest_sorry' depends on axioms: [sorryAx]";;
esac
EOF

cat >"$BIN/lake" <<'EOF'
#!/usr/bin/env bash
echo "lake $*" >>"$MOCK_CALLS"
ok3() { printf "%s\n" "'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]" \
  "'ATK.Terminal.RH.produtor_vazio' depends on axioms: [propext, Classical.choice, Quot.sound]" \
  "'ATK.MordellWeilGeral.mordellWeil' depends on axioms: [propext, Classical.choice, Quot.sound]" \
  "'ATK.NSCriterio.criterio' depends on axioms: [propext, Classical.choice, Quot.sound]"; }
case "$1" in
  update) echo "lake update must never run"; exit 99;;
  exe) [ "${MOCK_CACHE:-ok}" = ok ] || { echo "cache: failed"; exit 1; }; echo "cache ok";;
  build)
    [ "${MOCK_MANIFEST:-}" = mutate ] && echo " " >>lake-manifest.json
    [ "${MOCK_BUILD:-ok}" = ok ] || { echo "error: build failed"; exit 1; }
    echo "Build completed successfully.";;
  env)
    f="$3"
    case "$f" in
      gate/MinimalTargets.lean)
        case "${MOCK_AUDIT:-ok}" in
          ok) ok3;;
          missing) ok3 | head -3;;
          sorry) ok3 | sed '3s/propext,/propext, sorryAx,/';;
          typeerr) echo "MinimalTargets.lean:22:0: error: type mismatch"; exit 1;;
        esac;;
      gate/BridgeTargets.lean)
        case "${MOCK_AUDIT:-ok}" in
          ok) ok3 | sed -n '3,4p';;
          missing) ok3 | sed -n '3p';;
          sorry) ok3 | sed -n '3,4p' | sed '2s/propext,/propext, sorryAx,/';;
          typeerr) echo "BridgeTargets.lean:15:0: error: type mismatch"; exit 1;;
        esac;;
      gate/FidelityTargets.lean)
        case "${MOCK_FID:-ok}" in
          ok) printf "%s\n" "'ATK.YMFidelidade.nucleo_de_fiel' depends on axioms: [propext]" "'ATK.YMFidelidade.fiel_vacuo_iff' depends on axioms: [propext]";;
          missing) echo "'ATK.YMFidelidade.nucleo_de_fiel' depends on axioms: [propext]";;
          typeerr) echo "FidelityTargets.lean:12:2: error: type mismatch"; exit 1;;
        esac;;
      gate/ClayBealTargets.lean)
        case "${MOCK_CB:-ok}" in
          ok) printf "%s\n" "'ATK.FinalRootClayBeal.fecha' depends on axioms: [propext, Classical.choice, Quot.sound]" "'ATK.FinalRootClayBeal.de_sete' depends on axioms: [propext, Classical.choice, Quot.sound]";;
          sorry) printf "%s\n" "'ATK.FinalRootClayBeal.fecha' depends on axioms: [propext, sorryAx]" "'ATK.FinalRootClayBeal.de_sete' depends on axioms: [propext]";;
          typeerr) echo "ClayBealTargets.lean:8:2: error: type mismatch"; exit 1;;
        esac;;
      gate/FidelityBundleTargets.lean)
        case "${MOCK_FID_BUNDLE:-ok}" in
          ok) printf "%s\n" "'ATK.YMFidelidade.livros_ym_no_vacuo' depends on axioms: [propext]" "'ATK.YMFidelidade.nucleo_de_testemunhas' depends on axioms: [propext]" "'ATK.YMFidelidade.raiz_de_testemunhas_fieis' depends on axioms: [propext, Classical.choice, Quot.sound]";;
          fail) echo "FidelityBundleTargets.lean:1:0: error: unknown module"; exit 1;;
        esac;;
      ATK/BSDUniversalCoefficientBound.lean)
        case "${MOCK_CAND:-ok}" in
          ok) echo "'ATK.BSDUniversalCoefficientBound.global_bound' depends on axioms: [propext, Classical.choice, Quot.sound]";;
          fail) echo "BSDUniversalCoefficientBound.lean:9:2: error: unsolved goals"; exit 1;;
        esac;;
      *)
        [ "$(basename "$f" .lean)" = "${MOCK_MODULE_FAIL:-}" ] && { echo "$f:1:0: error: mock"; exit 1; }
        echo "ok $f";;
    esac;;
esac
EOF
chmod +x "$BIN/lean" "$BIN/lake"

commit_fixture() {
  git -C "$1" init -q
  git -C "$1" -c user.name=mock -c user.email=mock@example.invalid add -A
  git -C "$1" -c user.name=mock -c user.email=mock@example.invalid commit -qm fixture
  git -C "$1" rev-parse HEAD
}

pinned_fixture() {
  local d
  d="$(mktemp -d "$WORK/pinned.XXXXXX")"
  mkdir -p "$d/scripts" "$d/atk-kernel/ATK/Terminal" "$d/tmp"
  cp "$REPO/scripts/kernel_gate_pinned.sh" "$d/scripts/"
  cp "$REPO/atk-kernel/lake-manifest.json" "$REPO/atk-kernel/lean-toolchain" "$REPO/atk-kernel/lakefile.toml" "$d/atk-kernel/"
  echo "-- mock" >"$d/atk-kernel/ATK/Terminal/RH.lean"
  echo "-- mock" >"$d/atk-kernel/ATK/MordellWeilGeral.lean"
  echo "-- mock" >"$d/atk-kernel/ATK/BSDUniversalCoefficientBound.lean"
  printf '.lake/\n' >"$d/atk-kernel/.gitignore"
  printf 'tmp/\n' >"$d/.gitignore"
  echo "$d"
}

targets_fixture() {
  local d
  d="$(mktemp -d "$WORK/targets.XXXXXX")"
  mkdir -p "$d/atk-kernel/ATK"
  cp -r "$REPO/atk-kernel/gate" "$d/atk-kernel/gate"
  [ -d "$d/atk-kernel/gate/runs" ] && mv "$d/atk-kernel/gate/runs" "$d/previous_runs"
  cp "$REPO/atk-kernel/lake-manifest.json" "$REPO/atk-kernel/lean-toolchain" "$REPO/atk-kernel/lakefile.toml" "$d/atk-kernel/"
  echo "theorem dummy : True := trivial" >"$d/atk-kernel/ATK/Dummy.lean"
  echo "import ATK.Dummy" >"$d/atk-kernel/ATK.lean"
  echo "$d"
}

PASSES=0
FAILS=0
record() { # name ok detail
  if [ "$2" = 1 ]; then PASSES=$((PASSES + 1)); v=PASS; else FAILS=$((FAILS + 1)); v=FAIL; fi
  printf '%-48s %s | %s\n' "$1" "$v" "$3"
}

pinned() { # name want_exit want_marker [tamper] env...
  local name=$1 want=$2 wantmark=$3 tamper=$4; shift 4
  local d sha rc report marker upd target
  d="$(pinned_fixture)"
  sha="$(commit_fixture "$d")"
  target="$sha"
  [ "$tamper" = dirty ] && echo "-- edit" >>"$d/atk-kernel/ATK/MordellWeilGeral.lean"
  [ "$tamper" = wrongsha ] && target=0000000000000000000000000000000000000000
  : >"$d/calls"
  rc=0
  (cd "$d" && env PATH="$BIN:$PATH" MOCK_CALLS="$d/calls" TMPDIR="$d/tmp" TARGET_SHA="$target" "$@" \
    sh scripts/kernel_gate_pinned.sh >"$d/out.txt" 2>&1) || rc=$?
  report="$(sed -n 's/^REPORT_DIR=//p' "$d/out.txt")"
  marker=0
  [ -n "$report" ] && [ "$(cat "$report/status" 2>/dev/null)" = REPRODUCTION_BUILD_PASSED ] && marker=1
  upd="$(grep -c 'lake update' "$d/calls")"
  local ok=0
  if [ "$want" = nonzero ]; then [ "$rc" -ne 0 ] && ok=1; else [ "$rc" -eq "$want" ] && ok=1; fi
  [ "$marker" -eq "$wantmark" ] && [ "$upd" -eq 0 ] || ok=0
  record "pinned: $name" "$ok" "exit=$rc marker=$marker lake_update=$upd"
}

targets() { # name want_exit want_cert [tamper] env...
  local name=$1 want=$2 wantcert=$3 tamper=$4; shift 4
  local d sha rc certs upd target extra=""
  d="$(targets_fixture)"
  sha="$(commit_fixture "$d")"
  target="$sha"
  [ "$tamper" = pin ] && echo "tampered" >>"$d/atk-kernel/lakefile.toml"
  [ "$tamper" = dirty ] && echo "-- edit" >>"$d/atk-kernel/ATK/Dummy.lean"
  [ "$tamper" = wrongsha ] && target=0000000000000000000000000000000000000000
  [ "$tamper" = nogit ] && mv "$d/.git" "$d/git.moved"
  : >"$d/calls"
  rc=0
  (cd "$d" && env PATH="$BIN:$PATH" MOCK_CALLS="$d/calls" TARGET_SHA="$target" "$@" \
    bash atk-kernel/gate/run_targets.sh >"$d/out.txt" 2>&1) || rc=$?
  certs="$(find "$d/atk-kernel/gate/runs" -name certificate.json 2>/dev/null | wc -l)"
  upd="$(grep -c 'lake update' "$d/calls")"
  local ok=0
  [ "$rc" -eq "$want" ] && [ "$certs" -eq "$wantcert" ] && [ "$upd" -eq 0 ] && ok=1
  if [ "$certs" -eq 1 ]; then
    extra="$(python3 -c 'import json,sys; c=json.load(open(sys.argv[1])); print("minimal=%s certified=%d bridges=%s/%d fidelity=%s/%d bundle=%s claybeal=%s/%d candidates=%s" % (c["minimal"]["passed"], len(c["minimal"]["certified"]), c["bridges"]["passed"], len(c["bridges"]["certified"]), c["fidelity"]["passed"], len(c["fidelity"]["certified"]), c["fidelity"]["bundle"], c["claybeal"]["passed"], len(c["claybeal"]["certified"]), [r["verdict"] for r in c["candidates"]["results"]]))' \
      "$(find "$d/atk-kernel/gate/runs" -name certificate.json)")"
    case "$name" in
      *"candidate fails"*) [[ "$extra" == *"minimal=True certified=4 "*"candidates=['NOT_CERTIFIED']"* ]] || ok=0 ;;
      *"claybeal"*) [[ "$extra" == *"claybeal=True/2"* ]] || ok=0 ;;
      *"bridges"*) [[ "$extra" == *"bridges=True/2"* ]] || ok=0 ;;
      *"fidelity bundle fails"*) [[ "$extra" == *"fidelity=True/2 bundle=NOT_CERTIFIED"* ]] || ok=0 ;;
      *"fidelity"*) [[ "$extra" == *"fidelity=True/2 bundle=CERTIFIED"* ]] || ok=0 ;;
      *"with candidates"*) [[ "$extra" == *"minimal=True certified=4 "*"candidates=['CERTIFIED']"* ]] || ok=0 ;;
      *) [[ "$extra" == *"minimal=True certified=4"* ]] || ok=0 ;;
    esac
  fi
  record "targets: $name" "$ok" "exit=$rc cert=$certs lake_update=$upd $extra $(grep -m1 GATE_FAIL "$d/out.txt")"
}

echo "== scripts/kernel_gate_pinned.sh (blob $(git -C "$REPO" hash-object scripts/kernel_gate_pinned.sh))"
pinned "all pass"                         0       1 -
pinned "lake build fails"                 nonzero 0 -        MOCK_BUILD=fail
pinned "manifest changed during build"    nonzero 0 -        MOCK_MANIFEST=mutate
pinned "cache fails"                      nonzero 0 -        MOCK_CACHE=fail
pinned "RH module fails"                  nonzero 0 -        MOCK_MODULE_FAIL=RH
pinned "MordellWeilGeral fails"           nonzero 0 -        MOCK_MODULE_FAIL=MordellWeilGeral
pinned "BSD candidate fails (blocks all)" nonzero 0 -        MOCK_CAND=fail
pinned "TARGET_SHA differs"               nonzero 0 wrongsha
pinned "tracked tree dirty"               nonzero 0 dirty
echo "   note: kernel_gate_pinned.sh does not check theorem presence, types or axioms by design"

echo "== atk-kernel/gate/run_targets.sh"
targets "selftest only"                    0 0 -        GATE_MODE=selftest
targets "selftest,minimal all pass"        0 1 -        GATE_MODE=selftest,minimal
targets "lake build fails"                 1 0 -        GATE_MODE=minimal MOCK_BUILD=fail
targets "manifest changed during build"    1 0 -        GATE_MODE=minimal MOCK_MANIFEST=mutate
targets "pin differs at start"             1 0 pin      GATE_MODE=minimal
targets "cache fails (no update fallback)" 1 0 -        GATE_MODE=minimal MOCK_CACHE=fail
targets "expected theorem missing"         1 0 -        GATE_MODE=minimal MOCK_AUDIT=missing
targets "sorryAx in transitive axioms"     1 0 -        GATE_MODE=minimal MOCK_AUDIT=sorry
targets "exact-type assertion fails"       1 0 -        GATE_MODE=minimal MOCK_AUDIT=typeerr
targets "lean accepts a type error"        1 0 -        GATE_MODE=selftest MOCK_LEAN_BROKEN=1
targets "TARGET_SHA differs"               1 0 wrongsha GATE_MODE=minimal
targets "tracked tree dirty"               1 0 dirty    GATE_MODE=minimal
targets "no .git, no source commit"        1 0 nogit    GATE_MODE=minimal TARGET_SHA=
targets "unknown mode"                     1 0 -        GATE_MODE=fast
targets "bridges all pass"                 0 1 -        GATE_MODE=selftest,bridges
targets "bridges: theorem missing"         1 0 -        GATE_MODE=bridges MOCK_AUDIT=missing
targets "bridges: sorryAx"                 1 0 -        GATE_MODE=bridges MOCK_AUDIT=sorry
targets "bridges: type assertion fails"    1 0 -        GATE_MODE=bridges MOCK_AUDIT=typeerr
targets "bridges: build fails"             1 0 -        GATE_MODE=bridges MOCK_BUILD=fail
targets "fidelity all pass"                0 1 -        GATE_MODE=selftest,fidelity
targets "fidelity bundle fails (non-block)" 0 1 -       GATE_MODE=fidelity MOCK_FID_BUNDLE=fail
targets "fidelity: theorem missing"        1 0 -        GATE_MODE=fidelity MOCK_FID=missing
targets "fidelity: statement mismatch"     1 0 -        GATE_MODE=fidelity MOCK_FID=typeerr
targets "claybeal all pass"                0 1 -        GATE_MODE=selftest,claybeal
targets "claybeal: sorryAx"                1 0 -        GATE_MODE=claybeal MOCK_CB=sorry
targets "claybeal: statement mismatch"     1 0 -        GATE_MODE=claybeal MOCK_CB=typeerr
targets "minimal with candidates"          0 1 -        GATE_MODE=minimal,candidates
targets "candidate fails, minimal intact"  0 1 -        GATE_MODE=minimal,candidates MOCK_CAND=fail
echo "PASSES=$PASSES FAILS=$FAILS  fixtures: $WORK"
[ "$FAILS" -eq 0 ]
