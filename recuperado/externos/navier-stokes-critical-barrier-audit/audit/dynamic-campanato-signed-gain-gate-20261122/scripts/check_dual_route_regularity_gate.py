#!/usr/bin/env python3
"""Fail-closed audit of two Navier–Stokes research routes; NOT a proof checker."""
import json
from pathlib import Path

p = Path(__file__).resolve().parents[1] / "audit/dual-route-regularity/GATE.json"
d = json.loads(p.read_text(encoding="utf-8"))
assert d["schema_version"] == 1
assert d["gate"] == "NS_DUAL_ROUTE_UNCONDITIONAL"
assert d["status"] == "OPEN", "No analytic proof certification mechanism is implemented"
assert d["unconditional_global_regularity_certified"] is False
assert d["evidence"] == []
expected = {
    "signed_stretching": {"frequency_cancellation_from_ns", "noncircular_time_integrability", "global_continuation"},
    "blowup_exclusion": {"compactness_for_all_candidate_singularities", "nontrivial_profile_extraction", "liouville_exclusion_all_profiles", "global_continuation"},
}
assert set(d["routes"]) == set(expected)
for route, keys in expected.items():
    assert set(d["routes"][route]) == keys
    assert all(d["routes"][route][k] is False for k in keys)
print("DUAL_ROUTE_AUDIT=PASS")
print("UNCONDITIONAL_GLOBAL_REGULARITY_CERTIFIED=false")
print("ANALYTIC_OBLIGATIONS=OPEN")
