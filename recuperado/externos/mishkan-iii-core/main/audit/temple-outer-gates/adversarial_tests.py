import copy
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("verify_outer_gates", HERE / "verify_outer_gates.py")
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)

manifest = json.loads((HERE / "gate_manifest.json").read_text())

def must_reject(name, fn):
    try:
        fn()
    except Exception:
        print("EXPECTED_RED:", name)
        return
    raise SystemExit("ADVERSARIAL_FAIL_ACCEPTED:" + name)

must_reject("sorry", lambda: v.scan_no_placebo("theorem bad : True := by\n  sorry\n"))
must_reject("hidden_axiom", lambda: v.scan_no_placebo("axiom hiddenBridge : Prop\n"))
must_reject("wrong_sha", lambda: v.validate_source_lock({**manifest, "source_head_exact": "0"*40}))

def swapped_quantifier():
    m = copy.deepcopy(manifest)
    m["quantifier_guard"]["exists_delta_forall_u"] = False
    m["quantifier_guard"]["forall_u_exists_delta_u"] = True
    v.validate_quantifier_guard(m)
must_reject("quantifier_swap_exists_forall_vs_forall_exists", swapped_quantifier)

must_reject("historical_file_modified", lambda: v.validate_diff(["M\tREADME.md"]))
must_reject("addition_outside_namespace", lambda: v.validate_diff(["A\tcore/Injected.lean"]))

lean = (HERE / "TempleOuterGates.lean").read_text()
if "theorem no_skip_G5" not in lean:
    raise SystemExit("ADVERSARIAL_FAIL: missing formal no-skip-G5 theorem")

print("EXPECTED_RED: skip_G5 (kernel theorem present)")
print("ADVERSARIAL_SUITE=PASS")
