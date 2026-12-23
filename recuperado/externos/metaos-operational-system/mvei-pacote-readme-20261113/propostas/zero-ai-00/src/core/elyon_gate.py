"""External Elyon seal adapter.

Genesis_Elyon is not imported and cannot be modified through this adapter.
The machine may reach REVIEW_PENDING, never automatic approval.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from enum import Enum
from pathlib import Path


class ElyonState(str, Enum):
    SEALED_CLOSED = "SEALED_CLOSED"
    REVIEW_PENDING = "REVIEW_PENDING"


@dataclass(frozen=True)
class UpstreamReadiness:
    ainum_certified: bool
    os_measured_boot_green: bool
    hub_threshold_met: bool
    hub_production_crypto_verified: bool
    app_sandboxed: bool
    all_required_gates_pass: bool


@dataclass(frozen=True)
class ElyonDecision:
    state: ElyonState
    automatic_approval: bool
    reason: str


class ElyonExternalGate:
    def __init__(self, seal_path: str | Path | None = None):
        if seal_path is None:
            seal_path = Path(__file__).resolve().parents[2] / "config" / "elyon_external_seal_v1.json"
        with open(seal_path, encoding="utf-8") as f:
            self.seal = json.load(f)

        if self.seal["schema"] != "ELYON_EXTERNAL_SEAL_V1":
            raise ValueError("unsupported Elyon seal schema")
        if self.seal["automatic_symbolic_approval"] is not False:
            raise ValueError("automatic Elyon approval is forbidden")
        if self.seal["repository_dependency"] is not False:
            raise ValueError("Elyon must remain outside the runtime dependency graph")
        if self.seal["expected_state"] != "SEALED_CLOSED":
            raise ValueError("Elyon source state must be sealed")

    def evaluate(self, readiness: UpstreamReadiness) -> ElyonDecision:
        checks = (
            readiness.ainum_certified,
            readiness.os_measured_boot_green,
            readiness.hub_threshold_met,
            readiness.hub_production_crypto_verified,
            readiness.app_sandboxed,
            readiness.all_required_gates_pass,
        )
        if not all(checks):
            return ElyonDecision(
                state=ElyonState.SEALED_CLOSED,
                automatic_approval=False,
                reason="one or more upstream prerequisites are not certified",
            )

        return ElyonDecision(
            state=ElyonState.REVIEW_PENDING,
            automatic_approval=False,
            reason="all machine gates passed; explicit human review is still required",
        )
