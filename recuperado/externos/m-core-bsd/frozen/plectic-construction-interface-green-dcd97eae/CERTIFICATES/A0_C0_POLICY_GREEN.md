# A0 C0 Exact-Discovery Policy GREEN Certificate

Certified code SHA: `611517d9977fa2a6eff061db0b45c72b9696d2f3`

Frozen ref: `frozen/a0-c0-policy-green-611517d9`

Workflow: `a0-preaudit`
Run ID: `35175693198`
Job ID: `105056785471`
Conclusion: `success`

Companion certificate workflow run: `35175693176`, conclusion `success`.

## Gate result

The C0 exact-discovery policy is mechanically bound to `meta/c_layer_schema.json` through `meta/c0_identifier_allowlist.json` and `a0/Preaudit/ValidateMeta.py`.

Promotion policy:
- textual search = candidate generation only;
- unknown identifiers = `FOUND_PARTIAL`;
- `FOUND_EXACT` requires an explicitly allowlisted identifier and successful Lean `#check`;
- theorem trust additionally requires axiom inspection and rejection of `sorryAx` or project open axioms used as proof.

The allowlist subgate set and each subgate's layer list must exactly match `meta/c_layer_schema.json`; schema drift fails the metadata gate.

## Binding mathematical state

- C0 scientific status: `PARTIAL`
- `BSD_PROVED=false`
- `RANK_BRIDGE_PROVED=false`
- `LEADING_BRIDGE_PROVED=false`
- `OPEN_MATH_USED_AS_PROOF=false`

This certificate validates audit policy/infrastructure only. It does not assert BSD, BSD rank, refined BSD, general Sha finiteness, or mathematical absence of an object from all formal libraries.
