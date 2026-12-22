#!/usr/bin/env python3
"""Fail-closed status gate for the actual NS -> DynamicCampanato -> SignedGain bridge."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
P = ROOT / "audit/dynamic-campanato-signed-gain/GATE.json"
REQUIRED = (
    "campanato_uniform_for_actual_ns",
    "near_field_gain_from_pde",
    "far_field_constant_compensation",
    "far_field_oscillation_time_integrability",
    "integrated_net_production_all_subintervals",
    "noncircular_constants",
    "actual_ns_to_signed_gain",
)
ALLOWED = {"OPEN_BRIDGE", "CONDITIONAL", "PROVED"}

def check():
    data = json.loads(P.read_text(encoding="utf-8"))
    assert data["schema_version"] == 1
    assert data["gate"] == "NS_DYNAMIC_CAMPANATO_SIGNED_GAIN"
    assert data["status"] in ALLOWED
    claims = data["claims"]
    assert set(claims) == set(REQUIRED), "Missing or unexpected analytic obligations"
    assert all(type(v) is bool for v in claims.values())
    assert isinstance(data["evidence"], list)
    if data["status"] == "PROVED":
        assert all(claims.values()), "PROVED requires all analytic obligations"
        assert data["evidence"], "PROVED requires independently inspectable evidence"
        raise AssertionError("PROVED cannot be self-certified by JSON or conditional Lean interfaces; independent analytic verification is required")
    if all(claims.values()):
        raise AssertionError("All claims true with gate not PROVED: inconsistent state")
    print(f"NS_DYNAMIC_CAMPANATO_SIGNED_GAIN={data['status']}")
    print("ANALYTIC_BRIDGE_CERTIFIED=false")
    print("GLOBAL_REGULARITY_CERTIFIED=false")

if __name__ == "__main__":
    check()
