# M-Core — Research evaluation dossier
## Executive summary
M-Core is an independent experimental formal-audit architecture for AI-assisted mathematical research. Its central question is whether dependency tracking, explicit proof obligations, counterexamples and proof-assistant verification can reduce unsupported mathematical claims. We seek technical evaluation, not recognition of a Millennium Prize solution.

## Technical white paper
The frozen core is (I,S0,DAG_rule), with immutable initial state and downstream-only dependency rules. Four admissibility checks are amplitude homogeneity (A1), self-reference (A2), zero-locus regularization (A3), and critical scaling (A4). An adapter passing an interface does not prove its target conjecture. Structural provenance is distinct from numerical equality; exact cancellation is not truncation. No claim of novelty over existing formal methods is made without comparative review.

Pipeline: candidate -> typed statement -> dependency graph -> admissibility checks -> proof attempt -> Lean kernel check -> axiom and statement audit -> status ledger -> publication. This is a proposed end-to-end evaluation workflow, not a claim of fully implemented automation.

## Evidence inventory
Source: conditional/PROOF_SEARCH.md, historical audit dated 2026-10-13: 32 repositories, 2210 branches, 4858 distinct Lean files, 688 target-related declarations: 492 conditional, 108 equivalences, 39 negations, 27 holes, 12 axiom-dependent, 7 vacuity audits, 3 unconditional declarations all expressing SAT membership in NP in the lane model. The source reports historical CI for these three; no fresh compilation was performed for this dossier. These are not 688 verified theorems. The README specifies a planned 24-test budget (5 meta, 12 boundary, 7 membership), not a measured pass count.

## Evaluation protocol
Freeze source commits and Lean/Mathlib versions. Select a stratified task set from the historical categories; remove duplicates and hold out related statements together. Include circular hypotheses, degenerate models, incomplete proofs and genuine unconditional auxiliary lemmas. Compare model-only, model+Lean, and model+Lean+M-Core under equal token/time/tool budgets. Use blinded statement review. Report kernel acceptance, statement fidelity, unsupported promotion rate, counterexample detection, repair rate, cost and latency. Record denominators, confidence intervals and failures. No benchmark scores are claimed yet.

## Certification schema
Each record: task_id, repository, commit, file, declaration, canonical_statement, hypotheses, dependency_ids, toolchain, build_command, build_exit_code, axiom_output, statement_review, evidence_uri, status.
Statuses: VERIFIED (build and statement/axiom audit complete), CONDITIONAL (explicit premises retained; separate build status), COMPUTATIONAL_EVIDENCE (finite experiment), OPEN (missing proof), DEFINITION_INTERFACE (not a proof). Missing evidence fails closed. No custom axioms or sorryAx may silently discharge a target.

## Reproduction
For each selected Lean project, checkout pinned commit, install its lean-toolchain, restore pinned dependencies, run lake build from project root, inspect #print axioms for each selected declaration and archive logs. A successful build alone does not establish intended semantics. Do not substitute a different theorem or local definition for a canonical target.

## Case study
Riemann: positive integral moments and logarithmic moments are different objects. The public notes SU141–SU145 and SU151–SU155 document a counterexample to generic transfer and a conditional spectral gate. Universal positivity remains open. Navier–Stokes: the A2 rule rejects a coefficient whose evaluation depends on the very vorticity bound it is meant to prove.

## Collaboration request
We seek independent technical review, advice on benchmark design, access to suitable computational resources, and potential collaboration on formal reasoning reliability. No funding or partnership is assumed.

## Submission readiness
Prepared: executive summary, technical architecture, historical inventory, evaluation protocol, certificate schema, reproduction instructions, collaboration request.
Pending: current pinned theorem manifest, fresh builds, measured benchmark, independent novelty review, public release/privacy review and actual submission.
Public example: https://github.com/ShantiDraconis/atk-riemann-public
Internal source: README.md and conditional/PROOF_SEARCH.md in M-Core. Share only after access and privacy review.
