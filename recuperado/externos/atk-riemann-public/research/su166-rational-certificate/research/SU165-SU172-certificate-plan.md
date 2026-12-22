# SU165–SU172 — rational certificate route

Status: RH OPEN. No new Lean build or rigorous numerical certificate is claimed.

## SU166 — exact algebraic implication

For positive R0, if R0 < 14/5 and R1 > 25/16, then
15 + R0(3R1-10) = 15 - (85/16)R0 + 3R0(R1-25/16) > 1/8.
For positive moments M0,...,M3 with Rn = Mn M(n+2)/M(n+1)^2,
the premises are equivalent to 5 M0 M2 < 14 M1^2 and
25 M2^2 < 16 M1 M3.

This is a sufficient finite criterion for the SU164 margin, not RH.

## Gates
- SU165: reproduce numerical moments using the exact XiMomentos kernel normalization.
- SU166: algebraic implication proved on paper; Lean compilation pending.
- SU167: implement outward-rounded quadrature with explicit error bounds.
- SU168: prove all spatial and series tail bounds; verify the finite inequalities.
- SU169: identify the exact logarithmic moment sequence and required universal conditions.
- SU170: prove universal conditions or identify counterexamples.
- SU171: audit equivalence to the official RH statement, including analytic hypotheses.
- SU172: independent Lean compilation and transitive axiom audit.

Previously discussed decimal intervals are not reproducible certificates and must not be marked PASS without implementation and independent checks.

OPEN_MATH = true
CLOSED_MATH = false
