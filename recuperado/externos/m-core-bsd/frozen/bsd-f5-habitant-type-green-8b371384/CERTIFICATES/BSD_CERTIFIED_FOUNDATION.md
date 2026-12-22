# BSD Certified Foundation Manifest

Canonical base:
- frozen/bsd-post-frontier-classified-green-1cecdb01
- SHA: 1cecdb0117fcc38ac13b5b315ab80736f64bc9f1

Reused certificate inventory:
- K0_GREEN.md through K14_GREEN.md
- TOTAL_GREEN.md
- FINAL_REPRO.md
- OPEN_MATH_CLOSURE_THEOREM.md
- BSD_ABSTRACT_HIGH_RANK_CLOSED_NEGATIVE.md
- BSD_CURRENT_FRONTIER_OPEN_MATH_ZERO.md

Reuse rule:
- consume certified/frozen artifacts by exact provenance;
- do not recompute a certified prefix;
- do not reopen CLOSED_NEGATIVE routes;
- do not promote audit/frontier closure to BSD mathematical closure.

Formal aggregate:
- lean/MCore/BSD/CertifiedFoundation.lean

Current ATK foundation state:
- OPEN_MATH frontier count = 0
- post-frontier hard atomic count = 0
- frontier closure theorem enabled
- concrete elliptic-curve carrier missing
- same-curve BSD proof term missing
- BSD mathematical closure = false

Next admissible attack:
- introduce a concrete elliptic-curve carrier and exact same-domain arithmetic/analytic maps,
  then construct an actual proof term; all prior certified layers are dependencies, not work to repeat.
