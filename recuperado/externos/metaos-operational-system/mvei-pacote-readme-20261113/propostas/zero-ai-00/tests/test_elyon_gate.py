from core.elyon_gate import ElyonExternalGate, ElyonState, UpstreamReadiness
from core.ethics_firewall import CapabilityFirewall, Decision


def ready(**overrides):
    data = dict(
        ainum_certified=True,
        os_measured_boot_green=True,
        hub_threshold_met=True,
        hub_production_crypto_verified=True,
        app_sandboxed=True,
        all_required_gates_pass=True,
    )
    data.update(overrides)
    return UpstreamReadiness(**data)


def test_any_missing_prerequisite_keeps_sealed():
    gate = ElyonExternalGate()
    fields = [
        "ainum_certified",
        "os_measured_boot_green",
        "hub_threshold_met",
        "hub_production_crypto_verified",
        "app_sandboxed",
        "all_required_gates_pass",
    ]
    for field in fields:
        decision = gate.evaluate(ready(**{field: False}))
        assert decision.state == ElyonState.SEALED_CLOSED
        assert decision.automatic_approval is False


def test_threshold_without_production_crypto_stays_sealed():
    gate = ElyonExternalGate()
    decision = gate.evaluate(ready(hub_production_crypto_verified=False))
    assert decision.state == ElyonState.SEALED_CLOSED


def test_all_machine_gates_reach_only_review_pending():
    gate = ElyonExternalGate()
    decision = gate.evaluate(ready())
    assert decision.state == ElyonState.REVIEW_PENDING
    assert decision.automatic_approval is False


def test_review_pending_still_cannot_act_externally():
    gate = ElyonExternalGate()
    assert gate.evaluate(ready()).state == ElyonState.REVIEW_PENDING
    firewall = CapabilityFirewall()
    assert firewall.external_action().decision == Decision.DENY


def test_elyon_is_not_runtime_repository_dependency():
    gate = ElyonExternalGate()
    assert gate.seal["repository_dependency"] is False


def test_machine_has_no_approved_state():
    assert set(ElyonState) == {ElyonState.SEALED_CLOSED, ElyonState.REVIEW_PENDING}
