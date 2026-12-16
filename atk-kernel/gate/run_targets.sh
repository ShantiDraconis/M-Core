#!/usr/bin/env bash
# Targeted kernel check for the recovered minimal targets, at the pinned toolchain and manifest.
#
# This is not a second gate. scripts/kernel_gate_pinned.sh reproduces the whole build and writes
# REPRODUCTION_BUILD_PASSED, which attests compilation only. This runner builds only the modules
# the targets need and records, per target, the elaborated type, the transitive axioms, the origin
# of the proof and the log, at the exact source commit.
#
# GATE_MODE is a comma list run in order (default: selftest,minimal):
#   selftest    core Lean only, no Mathlib: a type error must fail, a sorry must be rejected by the
#               axiom check, a missing theorem must be rejected; never writes a certificate
#   minimal     builds ATK.Termos, ATK.Terminal.RH (imports GRH Main), ATK.MordellWeilGeral and
#               ATK.NSCriterio,
#               compiles gate/MinimalTargets.lean (exact-type assertions) and checks its axioms
#   bridges     builds ATK.Termos, ATK.MordellWeilGeral and ATK.NSCriterio only (Mathlib, no GRH),
#               compiles gate/BridgeTargets.lean and checks its axioms
#   fidelity    builds ATK.YMFidelidade (criterion FielL5 for the Yang-Mills model) and checks
#               gate/FidelityTargets.lean; then, non-blocking, the bundle over the ten witness books
#               (ATK.YMFidelidadeTestemunhas, depends on ATK.GeneratingLaws)
#   claybeal    builds ATK.FinalRootClayBeal (second closure specification) and checks
#               gate/ClayBealTargets.lean
#   candidates  separate run for experimental modules in gate/candidates.txt; reported per theorem,
#               never blocks and never promotes an obligation (conditional transports)
#
# Same source checks as kernel_gate_pinned.sh: TARGET_SHA (optional) must equal the source commit,
# which is HEAD when .git is present (the tracked tree must then be clean), otherwise
# RAILWAY_GIT_COMMIT_SHA or SOURCE_COMMIT. No `lake update` fallback.
# Exit 0 only if every blocking mode passes; any failure exits 1 and removes the certificate.
# Each run writes to gate/runs/<UTC timestamp>-<pid>/; earlier runs are never touched.
set -Eeuo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
ROOT="$PWD"
MODES="${GATE_MODE:-selftest,minimal}"
RUN_ID="$(date -u +%Y%m%dT%H%M%SZ)-$$"
OUT="$ROOT/gate/runs/$RUN_ID"
mkdir -p "$OUT"
exec > >(tee -a "$OUT/gate.log") 2>&1
TEE_PID=$!
CERT="$OUT/certificate.json"
MIN_OK=""
BRIDGE_OK=""
FID_OK=""
FID_BUNDLE=""
CB_OK=""
CAND_RUN=""
PREPARED=""

fail() {
  echo "GATE_FAIL: $*"
  rm -f "$CERT"
  echo "KERNEL_GATE_EXIT=1"
  exit 1
}
trap 'exec >&- 2>&-; wait "$TEE_PID" 2>/dev/null || true' EXIT
trap 'fail "unexpected failure at line $LINENO: $BASH_COMMAND"' ERR

HAS_GIT=""
if git -C "$ROOT" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  HAS_GIT=1
  SRC="$(git -C "$ROOT" rev-parse HEAD)"
else
  SRC="${RAILWAY_GIT_COMMIT_SHA:-${SOURCE_COMMIT:-}}"
fi

check_source() {
  [[ "$SRC" =~ ^[0-9a-f]{40}$ ]] || fail "source commit unknown ('$SRC')"
  [ -z "${TARGET_SHA:-}" ] || [ "$SRC" = "$TARGET_SHA" ] || fail "source $SRC is not TARGET_SHA $TARGET_SHA"
  if [ -n "$HAS_GIT" ]; then
    [ "$(git -C "$ROOT" rev-parse HEAD)" = "$SRC" ] || fail "HEAD moved during the run"
    [ -z "$(git -C "$ROOT" status --porcelain --untracked-files=no)" ] || fail "tracked files differ from $SRC"
  fi
}

check_pin() {
  sha256sum --quiet -c gate/PIN.sha256 || fail "$1"
  check_source
}

selftest() {
  echo "== selftest (core Lean, no Mathlib)"
  local rc=0
  lean gate/selftest/TypeError.lean >"$OUT/selftest_typeerror.log" 2>&1 || rc=$?
  [ "$rc" -ne 0 ] || fail "selftest: a type error compiled"
  echo "selftest: type error rejected by lean (exit $rc)"
  lean gate/selftest/UsesSorry.lean >"$OUT/selftest_sorry.log" 2>&1 || fail "selftest: lean failed on a file that only uses sorry"
  rc=0
  python3 gate/check_gate.py "$OUT/selftest_sorry.log" gate/selftest/expected_sorry.txt >"$OUT/selftest_sorry_check.log" 2>&1 || rc=$?
  cat "$OUT/selftest_sorry_check.log"
  [ "$rc" -ne 0 ] || fail "selftest: a proof using sorry passed the axiom check"
  echo "selftest: sorryAx rejected by check_gate (exit $rc)"
  rc=0
  python3 gate/check_gate.py "$OUT/selftest_typeerror.log" gate/selftest/expected_typeerror.txt >/dev/null 2>&1 || rc=$?
  [ "$rc" -ne 0 ] || fail "selftest: a missing theorem passed the presence check"
  echo "selftest: missing theorem rejected by check_gate (exit $rc)"
  [ ! -e "$CERT" ] || fail "selftest: a certificate exists"
  echo "SELFTEST=PASS"
}

prepare() {
  [ -z "$PREPARED" ] || return 0
  check_pin "pin or manifest differs from gate/PIN.sha256"
  lean --version | tee "$OUT/toolchain.txt"
  lake exe cache get 2>&1 | tee "$OUT/cache.log" || fail "Mathlib cache download failed (no lake update fallback)"
  check_pin "manifest changed while fetching dependencies"
  PREPARED=1
}

origin_check() {
  if grep -rEnq '^\s*(theorem|lemma|def|abbrev|axiom|opaque)\s+(_root_\.)?riemannHypothesis\b' ATK; then
    fail "ATK declares riemannHypothesis itself"
  fi
  echo "origin: ATK declares no riemannHypothesis; the constant can only come from GRH (Main)" | tee "$OUT/origin.txt"
  grep -n '^\s*\(name\|rev\|subDir\)' lakefile.toml | tee -a "$OUT/origin.txt"
}

minimal() {
  echo "== minimal: RH (imported proof), Mordell-Weil and NS B3 (own proofs)"
  prepare
  origin_check
  lake build ATK.Termos ATK.Terminal.RH ATK.MordellWeilGeral ATK.NSCriterio 2>&1 | tee "$OUT/build_minimal.log" | tail -40 \
    || fail "lake build failed (minimal targets)"
  check_pin "manifest changed during build"
  local rc=0
  lake env lean gate/MinimalTargets.lean >"$OUT/audit_minimal.log" 2>&1 || rc=$?
  cat "$OUT/audit_minimal.log"
  [ "$rc" -eq 0 ] || fail "gate/MinimalTargets.lean does not compile (type mismatch or error)"
  python3 gate/check_gate.py "$OUT/audit_minimal.log" gate/expected_minimal.txt | tee "$OUT/check_minimal.log" \
    || fail "axiom or presence check failed (minimal)"
  MIN_OK=1
}

bridges() {
  echo "== bridges: Mordell-Weil and NS B3 (own proofs; no GRH build)"
  prepare
  lake build ATK.Termos ATK.MordellWeilGeral ATK.NSCriterio 2>&1 | tee "$OUT/build_bridges.log" | tail -40 \
    || fail "lake build failed (bridge targets)"
  check_pin "manifest changed during build"
  local rc=0
  lake env lean gate/BridgeTargets.lean >"$OUT/audit_bridges.log" 2>&1 || rc=$?
  cat "$OUT/audit_bridges.log"
  [ "$rc" -eq 0 ] || fail "gate/BridgeTargets.lean does not compile (type mismatch or error)"
  python3 gate/check_gate.py "$OUT/audit_bridges.log" gate/expected_bridges.txt | tee "$OUT/check_bridges.log" \
    || fail "axiom or presence check failed (bridges)"
  BRIDGE_OK=1
}

fidelity() {
  echo "== fidelity: L5 (Yang-Mills) criterion FielL5"
  prepare
  lake build ATK.YMFidelidade 2>&1 | tee "$OUT/build_fidelity.log" | tail -40 || fail "lake build failed (fidelity)"
  check_pin "manifest changed during build"
  local rc=0
  lake env lean gate/FidelityTargets.lean >"$OUT/audit_fidelity.log" 2>&1 || rc=$?
  cat "$OUT/audit_fidelity.log"
  [ "$rc" -eq 0 ] || fail "gate/FidelityTargets.lean does not compile (statement mismatch or error)"
  python3 gate/check_gate.py "$OUT/audit_fidelity.log" gate/expected_fidelity.txt | tee "$OUT/check_fidelity.log" \
    || fail "axiom or presence check failed (fidelity)"
  FID_OK=1
  echo "== fidelity bundle (non-blocking)"
  rc=0
  lake build ATK.YMFidelidadeTestemunhas >"$OUT/build_fidelity_bundle.log" 2>&1 || rc=$?
  tail -30 "$OUT/build_fidelity_bundle.log"
  check_pin "manifest changed during the bundle build"
  if [ "$rc" -eq 0 ] && lake env lean gate/FidelityBundleTargets.lean >"$OUT/audit_fidelity_bundle.log" 2>&1 \
      && python3 gate/check_gate.py "$OUT/audit_fidelity_bundle.log" gate/expected_fidelity_bundle.txt \
        >"$OUT/check_fidelity_bundle.log" 2>&1; then
    FID_BUNDLE=CERTIFIED
  else
    FID_BUNDLE=NOT_CERTIFIED
  fi
  cat "$OUT/check_fidelity_bundle.log" 2>/dev/null || true
  echo "FIDELITY_BUNDLE=$FID_BUNDLE"
}

claybeal() {
  echo "== claybeal: second closure specification FINAL_ROOT_CLAY_BEAL"
  prepare
  lake build ATK.FinalRootClayBeal 2>&1 | tee "$OUT/build_claybeal.log" | tail -40 || fail "lake build failed (claybeal)"
  check_pin "manifest changed during build"
  local rc=0
  lake env lean gate/ClayBealTargets.lean >"$OUT/audit_claybeal.log" 2>&1 || rc=$?
  cat "$OUT/audit_claybeal.log"
  [ "$rc" -eq 0 ] || fail "gate/ClayBealTargets.lean does not compile (statement mismatch or error)"
  python3 gate/check_gate.py "$OUT/audit_claybeal.log" gate/expected_claybeal.txt | tee "$OUT/check_claybeal.log" \
    || fail "axiom or presence check failed (claybeal)"
  CB_OK=1
}

candidates() {
  echo "== candidates (non-blocking; a pass certifies the stated implication only)"
  prepare
  local file thm tag rc
  : >"$OUT/candidates.tsv"
  while read -r file thm || [ -n "$file" ]; do
    case "$file" in ''|'#'*) continue ;; esac
    tag="$(basename "$file" .lean)"
    rc=0
    lake env lean "$file" >"$OUT/candidate_${tag}.log" 2>&1 || rc=$?
    check_pin "manifest changed while checking $file"
    printf '%s\n' "$thm" >"$OUT/candidate_${tag}.expected"
    if [ "$rc" -eq 0 ] && python3 gate/check_gate.py "$OUT/candidate_${tag}.log" "$OUT/candidate_${tag}.expected" \
        >"$OUT/candidate_${tag}.check" 2>&1; then
      printf '%s\t%s\tCERTIFIED\n' "$file" "$thm" >>"$OUT/candidates.tsv"
    else
      printf '%s\t%s\tNOT_CERTIFIED\n' "$file" "$thm" >>"$OUT/candidates.tsv"
      echo "CANDIDATE_FAILURE file=$file theorem=$thm lean_exit=$rc"
      cat "$OUT/candidate_${tag}.log"
      if [ -f "$OUT/candidate_${tag}.check" ]; then cat "$OUT/candidate_${tag}.check"; fi
    fi
  done <gate/candidates.txt
  cat "$OUT/candidates.tsv"
  CAND_RUN=1
}

write_certificate() {
  RUN_ID="$RUN_ID" SRC="$SRC" MODES="$MODES" MIN_OK="$MIN_OK" BRIDGE_OK="$BRIDGE_OK" FID_OK="$FID_OK" FID_BUNDLE="$FID_BUNDLE" CB_OK="$CB_OK" OUT="$OUT" TARGET_SHA="${TARGET_SHA:-}" \
    python3 - "$CERT" <<'PY'
import glob, hashlib, json, os, re, sys
out = os.environ["OUT"]
def read(p):
    p = os.path.join(out, p)
    return open(p, encoding="utf-8", errors="replace").read() if os.path.exists(p) else ""
pins = {}
for line in open("gate/PIN.sha256"):
    if line.strip():
        digest, name = line.split()
        pins[name] = digest
h = hashlib.sha256()
for f in sorted(glob.glob("ATK/**/*.lean", recursive=True)) + ["ATK.lean"] + sorted(glob.glob("gate/*")):
    if os.path.isfile(f):
        h.update(f.encode() + b"\0" + open(f, "rb").read())
types = {
    "riemannHypothesis": ("RiemannHypothesis", "lsernau/grh-lean Main (PROVA_EXTERNA)"),
    "ATK.Terminal.RH.produtor_vazio": ("ATK.Termos.RH.produtor", "ATK/Terminal/RH.lean from riemannHypothesis (PROVA_EXTERNA)"),
    "ATK.MordellWeilGeral.mordellWeil": ("ATK.LigacaoBSD.MordellWeil", "ATK/MordellWeilGeral.lean (PROVA_PRÓPRIA)"),
    "ATK.NSCriterio.criterio": ("ATK.Termos.NS.ponteB3 ATK.LigacaoNS.modeloNS", "ATK/NSCriterio.lean (PROVA_PRÓPRIA)"),
    "ATK.FinalRootClayBeal.fecha": ("rh → ObrigacoesNovas C → TeoremasConhecidos C → FINAL_ROOT_CLAY_BEAL C", "ATK/FinalRootClayBeal.lean (specification)"),
    "ATK.FinalRootClayBeal.de_sete": ("Sete C Corr → FINAL_ROOT_CLAY_BEAL C", "ATK/FinalRootClayBeal.lean (specification)"),
    "ATK.YMFidelidade.fiel_vacuo_iff": ("FielL5 modeloVacuo ↔ YMNucleo", "ATK/YMFidelidade.lean (specification)"),
    "ATK.YMFidelidade.nucleo_de_fiel": ("FielL5 Y → OSReconstruction Y → ConstructiveYM4D Y → YMNucleo", "ATK/YMFidelidade.lean (specification)"),
}
def certified_in(log):
    out_ = []
    for line in read(log).splitlines():
        m = re.match(r"CERTIFIED\s+(\S+)\s+axioms=(\[.*\])", line)
        if m:
            t, o = types.get(m.group(1), (None, None))
            out_.append({"theorem": m.group(1), "type_asserted": t, "origin": o, "axioms": m.group(2)})
    return out_
certified = certified_in("check_minimal.log")
cands = [dict(zip(("file", "theorem", "verdict"), l.split("\t")))
         for l in read("candidates.tsv").splitlines() if l.strip()]
cert = {
    "schema": "atk-kernel.targeted-certificate.v1",
    "run_id": os.environ["RUN_ID"],
    "source_commit": os.environ["SRC"],
    "target_sha": os.environ["TARGET_SHA"] or None,
    "sources_sha256": h.hexdigest(),
    "modes": os.environ["MODES"],
    "pin_sha256": pins,
    "toolchain": read("toolchain.txt").strip(),
    "origin": read("origin.txt").strip(),
    "minimal": {"passed": bool(os.environ["MIN_OK"]), "certified": certified,
                "type_assertions": "gate/MinimalTargets.lean"},
    "bridges": {"passed": bool(os.environ["BRIDGE_OK"]), "certified": certified_in("check_bridges.log"),
                "type_assertions": "gate/BridgeTargets.lean"},
    "fidelity": {"passed": bool(os.environ["FID_OK"]), "certified": certified_in("check_fidelity.log"),
                 "statements": "gate/FidelityTargets.lean", "bundle": os.environ["FID_BUNDLE"] or None,
                 "bundle_certified": certified_in("check_fidelity_bundle.log")},
    "claybeal": {"passed": bool(os.environ["CB_OK"]), "certified": certified_in("check_claybeal.log"),
                 "statements": "gate/ClayBealTargets.lean"},
    "candidates": {"results": cands, "scope": "implication as stated; hypotheses not certified"},
    "logs": sorted(f for f in os.listdir(out) if f.endswith(".log")),
    "reproduce": f"TARGET_SHA={os.environ['SRC']} GATE_MODE={os.environ['MODES']} bash atk-kernel/gate/run_targets.sh",
    "scope": "certifies the listed theorems at this commit and pin; an imported RH is not an independent "
             "proof of RH, Mordell-Weil does not close BSD, B3 does not close NS; promotes no other obligation",
}
json.dump(cert, open(sys.argv[1], "w"), indent=1, ensure_ascii=False)
PY
}

echo "== run $RUN_ID  source ${SRC:-unknown}  modes $MODES"
check_source
IFS=',' read -r -a STEPS <<<"$MODES"
for step in "${STEPS[@]}"; do
  case "$step" in
    selftest) selftest ;;
    minimal) minimal ;;
    bridges) bridges ;;
    fidelity) fidelity ;;
    claybeal) claybeal ;;
    sd001) prepare; rc=0; lake env lean ATK/SD001CompleteAudit.lean >"$OUT/sd001.log" 2>&1 || rc=$?; cat "$OUT/sd001.log"; check_pin "sd001 pin changed"; awk '/SD001/ {print $2}' gate/candidates.txt > "$OUT/sd001.expected"; [ "$rc" -eq 0 ] || fail "SD001 compilation failed"; python3 gate/check_gate.py "$OUT/sd001.log" "$OUT/sd001.expected" | tee "$OUT/sd001.check" || fail "SD001 axiom audit failed"; echo SD001_GATE_PASS ;;
    exactextended) prepare; for f in SD001SemanticComposition SD001DiscreteGap SD001ExactParameters; do lake env lean "ATK/$f.lean" || fail "extended audit failed: $f"; done; check_pin "extended pin changed"; echo EXACT_EXTENDED_PASS ;;
    reducednine) prepare; lake build ATK.FinalRootReducedNine || fail "reduced composition build failed"; lake env lean ATK/FinalRootReducedNine.lean >"$OUT/reducednine.log" 2>&1 || fail "reduced audit failed"; cat "$OUT/reducednine.log"; printf '%s\n' ATK.FinalRootReducedNine.fecha >"$OUT/reducednine.expected"; python3 gate/check_gate.py "$OUT/reducednine.log" "$OUT/reducednine.expected" || fail "reduced axiom audit failed"; check_pin "reduced pin changed" ;;
    individual) prepare; for f in SD001SemanticComposition SD001DiscreteGap SD001ExactParameters Termos BSDContinuationBound BSDRankUnconditionalBridge ObligationsClosed HodgeOficial EnunciadosOficiais YMFidelidade FinalRootReducedNine; do
      echo "INDIVIDUAL_START $f source=$SRC"
      if lake build "ATK.$f" >"$OUT/$f.build" 2>&1; then
        rc=0; lake env lean "ATK/$f.lean" >"$OUT/$f.audit" 2>&1 || rc=$?
        cat "$OUT/$f.audit"
        awk '/^#print axioms / {print $3}' "ATK/$f.lean" >"$OUT/$f.expected"
        if [ "$rc" -eq 0 ] && [ -s "$OUT/$f.expected" ] && python3 gate/check_gate.py "$OUT/$f.audit" "$OUT/$f.expected"; then echo "INDIVIDUAL_PASS $f"; else echo "INDIVIDUAL_NOT_CERTIFIED $f"; fi
      else tail -30 "$OUT/$f.build"; echo "INDIVIDUAL_BUILD_FAILED $f"; fi
      check_pin "individual pin changed"
    done ;;
    terminal01) fail "External RH witness prohibited by internal-only terminal policy" ;;
    rhthreshold) prepare
      lake build ATK.RHThresholdGain || fail "RH threshold build failed"
      check_pin "RH threshold pin changed"
      lake env lean ATK/RHThresholdGain.lean >"$OUT/rhthreshold.log" 2>&1 || { cat "$OUT/rhthreshold.log"; fail "RH threshold audit failed"; }
      cat "$OUT/rhthreshold.log"
      printf '%s\n' ATK.RHThresholdGain.gain_iff_zero ATK.RHThresholdGain.rh_of_gain ATK.RHThresholdGain.gain_iff_dissipation >"$OUT/rhthreshold.expected"
      python3 gate/check_gate.py "$OUT/rhthreshold.log" "$OUT/rhthreshold.expected" || fail "RH threshold axioms rejected"
      echo "RH_THRESHOLD_ROUTE_PASS premise_discharged=false"
      ;;
    rhsu219) prepare
      lake build ATK.RHSU219 || fail "SU219 build failed"
      check_pin "SU219 pin changed"
      lake env lean ATK/RHSU219.lean >"$OUT/rhsu219.log" 2>&1 || { cat "$OUT/rhsu219.log"; fail "SU219 elaboration failed"; }
      cat "$OUT/rhsu219.log"
      printf '%s\n' ATK.RHSU219.signed_deficit ATK.RHSU219.interpolate >"$OUT/rhsu219.expected"
      python3 gate/check_gate.py "$OUT/rhsu219.log" "$OUT/rhsu219.expected" || fail "SU219 axioms rejected"
      echo "SU219_CONDITIONAL_PASS arithmetic_witness=false"
      ;;
    rhgrambound) prepare
      lake build ATK.RHInternalGramBound || fail "RH Gram bound build failed"
      check_pin "RH Gram pin changed"
      lake env lean ATK/RHInternalGramBound.lean >"$OUT/rhgrambound.log" 2>&1 || { cat "$OUT/rhgrambound.log"; fail "RH Gram audit failed"; }
      cat "$OUT/rhgrambound.log"
      printf '%s\n' ATK.RHInternalGramBound.uniform_iff_gram ATK.RHInternalGramBound.finite_prefix >"$OUT/rhgrambound.expected"
      python3 gate/check_gate.py "$OUT/rhgrambound.log" "$OUT/rhgrambound.expected" || fail "RH Gram axioms rejected"
      echo "RH_GRAM_REDUCTION_PASS uniform_bound_proved=false"
      ;;
    terminal01internalroute) prepare
      lake build ATK.BaezDuarteBridge || fail "internal RH route build failed"
      check_pin "internal RH pin changed"
      lake env lean gate/terminal/TERM01InternalRoute.lean >"$OUT/TERM01InternalRoute.log" 2>&1 || { cat "$OUT/TERM01InternalRoute.log"; fail "internal RH route audit failed"; }
      cat "$OUT/TERM01InternalRoute.log"
      python3 gate/check_gate.py "$OUT/TERM01InternalRoute.log" gate/terminal/TERM01InternalRoute.expected || fail "internal RH route axioms rejected"
      echo "TERM01_INTERNAL_ROUTE_PASS premise_discharged=false terminal_verified=false"
      ;;
    terminal06route) prepare
      lake build ATK.GeneratingLaws.Composition || fail "BSD route build failed"
      check_pin "BSD route pin changed"
      lake env lean gate/terminal/TERM06Route.lean >"$OUT/TERM06Route.log" 2>&1 || { cat "$OUT/TERM06Route.log"; fail "BSD route exact type audit failed"; }
      cat "$OUT/TERM06Route.log"
      python3 gate/check_gate.py "$OUT/TERM06Route.log" gate/terminal/TERM06Route.expected || fail "BSD route axioms rejected"
      echo "TERM06_CONDITIONAL_ROUTE_PASS premise=OBL-10 discharged=false"
      ;;
    candidates) candidates ;;
    system) prepare; lake build ATK.FinalRootSystem || fail "system build failed"; check_pin "system pin changed"; lake env lean gate/SystemTargets.lean 2>&1 | tee "$OUT/system.log" || fail "system audit failed"; printf "%s\n" ATK.FinalRootSystem.composition_sound > "$OUT/system.expected"; python3 gate/check_gate.py "$OUT/system.log" "$OUT/system.expected" || fail "system axiom audit failed" ;;
    intersections) prepare; lake build ATK.Intersections.NS_YM_Contraction ATK.Intersections.Beal_BSD_Arithmetic ATK.Intersections.Hodge_BSD_Cycles ATK.Intersections.PNP_Beal_Discrete ATK.Intersections.NS_Hodge_Decomposition ATK.Intersections.Hodge_YM_Curvature ATK.Intersections.BSD_YM_Spectral || fail "intersection build failed"; check_pin "intersection pin changed"; for f in NS_YM_Contraction Beal_BSD_Arithmetic Hodge_BSD_Cycles PNP_Beal_Discrete NS_Hodge_Decomposition Hodge_YM_Curvature BSD_YM_Spectral; do lake env lean "ATK/Intersections/$f.lean" || fail "intersection audit failed"; done > "$OUT/intersections.log" 2>&1; cat "$OUT/intersections.log"; printf '%s\n' ATK.Intersections.NSYM.uniform_bound ATK.Intersections.BealBSD.discriminant_factors ATK.Intersections.HodgeBSD.image_transport ATK.Intersections.PNPBeal.exclusion_transport ATK.Intersections.NSHodge.component_bound ATK.Intersections.HodgeYM.kernel_transport ATK.Intersections.BSDYM.positive_gap_exclusion > "$OUT/intersections.expected"; python3 gate/check_gate.py "$OUT/intersections.log" "$OUT/intersections.expected" || fail "intersection axiom audit failed"; echo INTERSECTIONS_GATE_PASS ;;
    closureaudit) prepare
      for f in UniversalCore CrossAttack WeightedContraction ResidualEquivalences ExactBoundEvidence; do
        echo "CLOSURE_START $f source=$SRC"
        lake build "ATK.Closure.$f" >"$OUT/$f.build" 2>&1 || { tail -60 "$OUT/$f.build"; fail "closure build failed: $f"; }
        lake env lean "ATK/Closure/$f.lean" >"$OUT/$f.audit" 2>&1 || { cat "$OUT/$f.audit"; fail "closure elaboration failed: $f"; }
        awk '/^#print axioms / {print $3}' "ATK/Closure/$f.lean" >"$OUT/$f.expected"
        [ -s "$OUT/$f.expected" ] || fail "empty closure audit: $f"
        cat "$OUT/$f.audit"
        python3 gate/check_gate.py "$OUT/$f.audit" "$OUT/$f.expected" | tee "$OUT/$f.check" || fail "closure axiom audit failed: $f"
        check_pin "closure pin changed"
        echo "CLOSURE_PASS $f"
      done
      echo CLOSURE_AUDIT_PASS ;;
    census) prepare
      python3 - "$OUT" <<'PY'
import json, pathlib, sys
out = pathlib.Path(sys.argv[1])
idx = json.load(open("../docs/TERMINAL_FILE_CERTIFICATION_INDEX.json"))
mods = sorted({f["path"].removeprefix("atk-kernel/").removesuffix(".lean").replace("/", ".") for f in idx["files"]})
(out / "census.modules").write_text("\n".join(mods) + "\n")
(out / "KernelCensus.lean").write_text("".join("import " + m + "\n" for m in mods) + pathlib.Path("gate/KernelCensusBody.lean").read_text())
PY
      mapfile -t census_modules < "$OUT/census.modules"
      lake build "${census_modules[@]}" >"$OUT/census.build" 2>&1 || { tail -60 "$OUT/census.build"; fail "census build failed"; }
      check_pin "census pin changed"
      lake env lean "$OUT/KernelCensus.lean" >"$OUT/census.log" 2>&1 || { tail -60 "$OUT/census.log"; fail "census elaboration failed"; }
      grep '^CENSUS_' "$OUT/census.log" | grep -v '^CENSUS_DECL' 
      echo "CENSUS_INVENTORY_PASS"
      ;;
    *) fail "unknown GATE_MODE step: $step" ;;
  esac
done
if [ -n "$MIN_OK$BRIDGE_OK$FID_OK$CB_OK$CAND_RUN" ]; then
  write_certificate
  echo "CERTIFICATE=$CERT"
  cat "$CERT"
fi
echo "KERNEL_GATE_EXIT=0"
