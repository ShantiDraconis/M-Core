# Shanti Draconis — coordinated external-worker interface
Source registries pinned to c6bd89894af5f0e29e8ac6a9c06ef3520a0d87d9. The plan includes **all 154 roles**, including A95–A112, 34 missions, all 24 registered obligations (10 bridges, 9 producer obligations including historical O1, 5 links), 7 positive terminal gates, 2 BSD subgates, faithful conjunction and FINAL_ROOT. Historical routes remain indexed; an alternative faithful proof can make a route unnecessary without proving its stronger statement. Refutations remain handled by the existing terminal auditor.

```sh
node mcnf/director_full_executor.mjs plan
node mcnf/director_full_executor.mjs preflight
node mcnf/director_full_executor.mjs run /absolute/path/to/isolated-worker /path/to/policy.json /new/output/directory
```

The worker is a user-supplied isolated executable that reads one JSON packet on stdin, invokes an actual model with independently enforced spending and output limits, and writes one JSON result to stdout. Each process receives one role, exact targets and recent unresolved steps. Responses are untrusted. Required fields: agent_id, result_type (candidate/counterexample/blocked/not_applicable), statement, assumptions array, dependencies array, derivation, first_unresolved, lean_candidate for candidate. No autonomous provider is bundled; this interface does not impersonate one.

Policy: remaining_budget_microusd (<=50000000), max_cost_per_call_microusd, max_jobs (1..154), timeout_ms (1000..300000), enforced_provider_cap_reference, optional worker_env_allowlist. The reference is an external prerequisite, not a verified billing control. Conservative reservation before every attempt, no retries, stop on malformed response. The operator must supply a truly isolated worker, enforce per-call/provider cost caps externally, verify remaining workspace budget and prevent network/deployment side effects. The subprocess timeout is not a security sandbox or monetary guarantee.

No candidate Lean source is executed automatically. After independent review in an isolated worktree, place genuine proofs in the correct modules, compile with pinned Lean/Mathlib, run the existing scripts/check_axioms.py and scripts/universal_green.py, and verify exact elaborated types, standard axioms, source hash and genuine models. The existing auditor has human-review linkage fields; do not mistake them for kernel proofs. Certificates remain unavailable until actual proofs and checks exist. No manual root hash or terminal flag promotion.

First Railway cloud run (7f34d457-8a81-41a4-abf2-525c429684d3) finished without new mathematics, no Lean/Lake, no per-role results. This executor refuses paid workers when Lean preflight fails. The implementation and pure planning/validation tests do not establish end-to-end execution or formal proof.

The GRH deployment is independent. No new deployment or CI requested.
