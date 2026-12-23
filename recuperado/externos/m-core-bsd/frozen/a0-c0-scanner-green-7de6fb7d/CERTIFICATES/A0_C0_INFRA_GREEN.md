# A0 C0 Infrastructure GREEN Certificate

- Certified code SHA: `abf45a2def9939f0fe9871fa5c03c7d520c46187`
- Frozen ref: `frozen/a0-c0-infra-green-abf45a2d`
- Workflow: `a0-preaudit`
- Run ID: `35174010612`
- Job ID: `105051596964`
- Conclusion: `success`
- Lean: `4.19.0`
- Mathlib: `c44e0c8ee63ca166450922a373c7409c5d26b00b`

## Gates executed

- immutable pin verification: GREEN
- isolated manifest resolution: GREEN
- resolved Mathlib revision verification: GREEN
- A-block real `#check`: GREEN
- B-block pinned-tree absence audit: GREEN
- C-block pinned-tree analytic audit: GREEN as an executable discovery audit
- C0 metadata/open-math firewall: `META_FIREWALL_GREEN`

## C0 discovery result

C0.1 through C0.8 reported `NOT_FOUND_EXACT / PARTIAL` for the audited elliptic-specific patterns. Generic analytic infrastructure reported `FOUND_PARTIAL`; it is not promoted to elliptic-specific evidence. C0.8 project anti-laundering source scan passed.

## Binding epistemic firewalls

- `BSD_PROVED=false`
- `RANK_BRIDGE_PROVED=false`
- `LEADING_BRIDGE_PROVED=false`
- `OPEN_MATH_USED_AS_PROOF=false`

## Scope

This certificate freezes the executable C0 audit infrastructure and its fail-closed metadata firewall only. It is **not** a C0 scientific-completion certificate and is **not** evidence that BSD, its rank bridge, its leading-term bridge, or general Tate–Shafarevich finiteness is proved. C0 scientific status remains `PARTIAL` until the evidence matrix is complete under `meta/c_layer_schema.json`.
