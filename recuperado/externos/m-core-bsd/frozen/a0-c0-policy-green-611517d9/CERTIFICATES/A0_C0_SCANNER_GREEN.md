# A0 C0 Scanner GREEN Certificate

Certified code SHA: `7de6fb7d76e59490a051a1c09c2cc0ecab516889`

Frozen ref: `frozen/a0-c0-scanner-green-7de6fb7d`

Workflow: `a0-preaudit`
Run ID: `35174782693`
Job ID: `105053957285`
Conclusion: `success`

Pinned environment:
- Lean `4.19.0`
- Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`

## Subgate results

| subgate | discovery_state | audit_status | exact_count |
|---|---|---|---:|
| C0.1 | NOT_FOUND_EXACT | PARTIAL | 0 |
| C0.2 | NOT_FOUND_EXACT | PARTIAL | 0 |
| C0.3 | NOT_FOUND_EXACT | PARTIAL | 0 |
| C0.4 | NOT_FOUND_EXACT | PARTIAL | 0 |
| C0.5 | NOT_FOUND_EXACT | PARTIAL | 0 |
| C0.6 | NOT_FOUND_EXACT | PARTIAL | 0 |
| C0.7 | NOT_FOUND_EXACT | PARTIAL | 0 |
| C0.8 | NOT_FOUND_EXACT | PARTIAL | 0 |

Generic bounded analytic-token discovery: `FOUND_PARTIAL`, count `393`. Generic infrastructure is not promoted to an elliptic-specific dependency.

C0.8 project anti-laundering source scan: `PASS`.

## Binding firewalls

- `BSD_PROVED=false`
- `RANK_BRIDGE_PROVED=false`
- `LEADING_BRIDGE_PROVED=false`
- `OPEN_MATH_USED_AS_PROOF=false`

## Interpretation

This is a technical scanner/audit certificate. `NOT_FOUND_EXACT` means no match for the audited elliptic-specific patterns in the exact pinned Mathlib tree; it is not a theorem of mathematical absence. The scientific C0 status remains `PARTIAL` until the evidence matrix is complete.

Textual discovery is candidate generation only. Future promotion to `FOUND_EXACT` must be backed by an explicitly admitted canonical identifier and real Lean elaboration (`#check`), with theorem trust/axiom inspection where applicable.
