# SE'ET V5 Proof Obligations

## Required Properties

| Property | Meaning |
| --- | --- |
| NoActuationWithoutEnable | Actuation requires an enable signal. |
| NoActuationWithoutSafety | Actuation requires safety validation. |
| FaultImpliesShutdown | Faults force shutdown. |
| RecoveryLessThanInput | Recovered power cannot exceed input power. |
| TelemetryRequiredForPulse | Valid pulses generate telemetry. |
| ValidLifecycleTransition | Show states follow valid lifecycle transitions. |
| DMXCommandMapsToValidState | DMX commands map to valid states. |
| EmergencyStopOverridesAll | Emergency stop has priority over every command. |

## Non-Goals

This layer does not prove symbolic mythology, historical decipherment or unlimited energy.

## No Bypass Rule

No final proof may rely on:

```text
NaN
undefined
division by zero
unjustified axiom
silent failure
unbounded operation
```
