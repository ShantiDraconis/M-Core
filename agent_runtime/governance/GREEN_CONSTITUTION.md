# M-Core — GREEN Constitution v1.0

Status: proposed normative baseline; effective only after repository integration and enforcement tests.

## Principles
Exploration is fail-open within isolated workspaces; certification is fail-closed. Shanti orchestrates; Final Root selects mathematical routes; neither certifies. A05 maintains policy; A06 alone authorizes certification after independent evidence. A01 commits state; A02 manages recovery checkpoints. Unknown, missing or stale evidence fails certification.

## Mandatory gates
All gates must pass for the same obligation, exact statement, source commit, dependency closure, toolchain and policy version.

| Gate | Requirement | Evidence |
|---|---|---|
| G01 | Exact target statement and intended mathematical semantics; no weakened surrogate | Statement hash and reviewed equivalence/translation |
| G02 | No circular proof or target leakage | Dependency DAG and provenance audit |
| G03 | No forbidden or quarantined dependencies | Allowlist and pre/post-production firewall reports |
| G04 | No sorry/admit/sorryAx or unauthorized axioms in transitive proof closure | Kernel declaration and axiom audit |
| G05 | Successful Lean kernel checking and lake build of the actual target | Exit status, target list, toolchain and build logs |
| G06 | Full transitive axiom closure matches approved foundational policy | #print axioms or equivalent trusted inspection; explicit allowlist |
| G07 | Independent clean reproduction, without untrusted cached artifacts | A10 reproduction attestation and logs |
| G08 | Immutable, content-addressed evidence with provenance | A09 manifest, hashes and authenticated attestations |
| G09 | No unresolved mathematical obligations or extra hypotheses relative to the original target | Obligation closure report and statement audit |

MCNF may model NULL, None, Undefined, NaN, sorry and admit as ordinary mathematical objects with explicit semantics. Their names alone do not constitute contamination. They cannot discharge proof obligations without valid kernel-checked arguments. No new MCNF axiom may silently strengthen the original target's foundational assumptions.

## Terminal outcomes
GREEN certifies the original target. DISPROVED certifies its negation or a valid counterexample. IMPOSSIBLE_PROVEN certifies a precisely scoped impossibility statement. INDEPENDENT certifies independence relative to an explicitly named formal system, with appropriate metatheoretic assumptions. Each terminal outcome requires G01–G09 applied to its own exact claim; it must not be reported as proof of the original target. EXHAUSTED is a resource/route status, never a theorem. CONDITIONAL records additional hypotheses and cannot become GREEN until those hypotheses are discharged or shown already entailed by the original assumptions.

## Enforcement and revocation
A06 verifies authenticated gate reports and issues a certificate bound to the evidence manifest. A01 atomically commits the authorized transition using expected revision and policy hash. Any changed statement, dependency, toolchain, evidence or policy invalidates applicability until revalidation. Suspected contamination or invalid evidence triggers quarantine and downstream invalidation. Historical certificates remain in the ledger as superseded or revoked, never silently overwritten. Policy changes require explicit maintainer approval, versioning and revalidation; no agent may waive a gate. Implementation must enforce these rules outside agent prompts, with protected storage and authenticated identities.
