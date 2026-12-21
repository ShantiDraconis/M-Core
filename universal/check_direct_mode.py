import json, sys
from pathlib import Path

p = Path(__file__).resolve().parent / "UNIVERSAL_MASTER_INDEX.json"
j = json.loads(p.read_text())
c = j["direct_mode_checkpoint"]
d = j["direct_execution"]
v = j["internal_validation_policy"]
expected = {"mode":"ECOSYSTEM_NATIVE_DIRECT","mandatory_historical_obligations":0,"mandatory_intermediate_routes":0,"external_proof_required":False,"external_reproduction_required":False,"archive_only":True}
errors = [k for k,x in expected.items() if c.get(k) != x]
for k in ("mandatory_after_each_verified_advance","mandatory_after_each_conclusion","append_only_history","deduplicate"):
    if c["update_protocol"].get(k) is not True: errors.append(k)
if d.get("mandatory_routes") != []: errors.append("mandatory_routes")
if v.get("mandatory_historical_routes") != 0 or v.get("external_proof_required") is not False or v.get("independent_external_reproduction_required") is not False: errors.append("internal_validation_policy")
for k,t in d["targets"].items():
    if t.get("required_intermediate_routes") != []: errors.append(k)

a = j["autonomous_convergence_policy"]
for k in ("creative_logic", "parallel_research", "reuse_existing_verified_results", "continue_after_failure", "automatic_checkpoint", "exact_kernel_verification"):
    if a.get(k) is not True: errors.append("autonomy." + k)
for k in ("external_proof_required", "duplicate_work", "circular_reasoning", "fabricated_certificates"):
    if a.get(k) is not False: errors.append("autonomy." + k)
if a.get("mode") != "AUTONOMOUS_DIRECT" or a.get("mandatory_historical_routes") != 0:
    errors.append("autonomy.mode")

if errors:
    sys.exit("DIRECT_MODE_REGRESSION: " + ", ".join(errors))
print("DIRECT_MODE_POLICY_PASS")
