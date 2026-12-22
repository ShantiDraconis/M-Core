# Meta-certificate specification

A certificate in this repository certifies evidence classification, provenance, and scope. It does **not** upgrade an OPEN_MATH statement into a theorem.

Required fields:

- certificate_id
- source_repository
- source_sha
- source_run (when applicable)
- exact_statement_or_route
- classification codes
- observation status
- positive scope: what the evidence establishes
- negative scope: what the evidence does **not** establish
- replacement route, if any
- evidence hash / immutable source pointer

Recommended certificate families:

- `FALSIFIED_FORMULATION_CERTIFICATE`
- `OPEN_GAP_CERTIFICATE`
- `REALIZABILITY_GAP_CERTIFICATE`
- `UNIFORMITY_GAP_CERTIFICATE`
- `GLOBAL_CLOSURE_GAP_CERTIFICATE`
- `NORMALIZATION_GAP_CERTIFICATE`
- `CROSS_PROBLEM_SIGNATURE_CERTIFICATE`
- `ENGINEERING_ERROR_AUDIT_CERTIFICATE`

Publication rule: only `VERIFIED_SOURCE` records may contribute to a publication-grade numerical claim.
