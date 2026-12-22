# MCNF behavior catalog

- [TruthFamilies.lean](TruthFamilies.lean): total annotated Boolean families, explicit origin/target, directions, power orders, and exhaustive evaluation. Proposed semantics; kernel compilation pending.


## Parameter determination v2

- [Linked individual parameter index](PARAMETER_INDEX.md)
- [Updated 6,400-pair matrix with evidence IDs](intersections_v2.csv)
- [Executable checks](check_parameters.py) and [observed local results](finite_checks.json); finite checks only.

- [148 individual parameter records](parameters.csv), with source, domain and resolution status.
- [31 scoped relations indexed in both directions](demonstrated_relations.csv) and [analytical evidence](RELATION_PROOFS.md).
- [Lean source](ParameterRelations.lean), five declarations, not compiled in this session.
- The 6,400-row original matrix remains a candidate ontology; the relation evidence file is a separate overlay.


148 independent specifications; 80 base families; 6,400 ordered family pairs. This is a research ontology, not a claim of new numbers or closed open proofs.

- [JSON registry](registry.json)
- [Cross-family matrix](intersections.csv): shared tags and illustrative semantic links, not 6,400 verified mathematical equivalences.
- [Contextual behavior sample](behavior_sample.csv): 18 targeted source matches across nine files, with commit, line and column; not a random or exhaustive sample.
- Matrix summary: 1,520 ordered pairs share at least one authored tag (including 80 diagonal identities); 4,880 have no shared tag in this ontology; 24 off-diagonal rows contain illustrative crosswalks. Shared tags are not proof of equivalence.
- [Observed token frequency](frequency.csv): GitHub indexed search, up to 100 files per query, case-insensitive word boundaries, deduplication by URL and excerpt. Counts are sample matches, not active proof holes, semantic behavior frequency or complete census. Code extension counts include comments/tests. Overlapping excerpts may still repeat a source occurrence.
- Lookup: `python research/mcnf/catalog/lookup.py 'NULL^+'` or `python research/mcnf/catalog/lookup.py 'Sorry^tail'`.

| ID | Expression | Domain | Value/behavior |
|---|---|---|---|
| MCNF-001 | [NULL](entries/null.md) | Option D or tagged absence | no intrinsic scalar |
| MCNF-002 | [None](entries/none.md) | Option D | none, distinct from zero |
| MCNF-003 | [NaN](entries/nan.md) | IEEE or typed result | no real value |
| MCNF-004 | [Undefined](entries/undefined.md) | partial function | no image in specified domain |
| MCNF-005 | [Sorry](entries/sorry.md) | proposition P in context Γ | P and missing proof term |
| MCNF-006 | [Admit](entries/admit.md) | proposition P in context Γ | assumed P |
| MCNF-007 | [Oops](entries/oops.md) | proof attempt | no completed theorem |
| MCNF-008 | [Zero](entries/zero.md) | ring | 0 |
| MCNF-009 | [Infinity](entries/infinity.md) | extended real or complex sphere | domain-specific infinity |
| MCNF-010 | [Indeterminate](entries/indeterminate.md) | germs | set of possible limits |
| MCNF-011 | [Error](entries/error.md) | Except E D | typed cause E |
| MCNF-012 | [Unknown](entries/unknown.md) | candidate set S | S subset D |
| MCNF-013 | [Bottom](entries/bottom.md) | ordered domain | ⊥ relative to order |
| MCNF-014 | [Singular](entries/singular.md) | functions or spaces | singularity type/order |
| MCNF-015 | [Empty](entries/empty.md) | sets | ∅ |
| MCNF-016 | [Missing](entries/missing.md) | indexed data | missing indices |
| MCNF-017 | [Void](entries/void.md) | types | language-specific |
| MCNF-018 | [Unit](entries/unit.md) | singleton type | * |
| MCNF-019 | [False](entries/false.md) | Boolean algebra | 0 as Boolean encoding |
| MCNF-020 | [True](entries/true.md) | Boolean algebra | 1 as Boolean encoding |
| MCNF-021 | [Contradiction](entries/contradiction.md) | classical logic | false under classical valuations |
| MCNF-022 | [Undecidable](entries/undecidable.md) | decision problem or formal theory | relative property |
| MCNF-023 | [Unprovable](entries/unprovable.md) | theory T | metamathematical assertion |
| MCNF-024 | [Independent](entries/independent.md) | theory T | relative independence |
| MCNF-025 | [Axiom](entries/axiom.md) | theory T | P |
| MCNF-026 | [Postulate](entries/postulate.md) | theory T | P |
| MCNF-027 | [Conjecture](entries/conjecture.md) | proposition | P |
| MCNF-028 | [Hypothesis](entries/hypothesis.md) | context Γ | P |
| MCNF-029 | [Open](entries/open.md) | obligation graph | goal P |
| MCNF-030 | [Pending](entries/pending.md) | transition system | state and requirements |
| MCNF-031 | [Partial](entries/partial.md) | partial function | f restricted to dom(f) |
| MCNF-032 | [Incomplete](entries/incomplete.md) | dependency graph | set of gaps |
| MCNF-033 | [Inconsistent](entries/inconsistent.md) | theory T | inconsistency |
| MCNF-034 | [Impossible](entries/impossible.md) | constraint set | empty solution set |
| MCNF-035 | [Unreachable](entries/unreachable.md) | transition system | not in Reach(s0) |
| MCNF-036 | [Divergent](entries/divergent.md) | sequences | e.g. n diverges in ℝ |
| MCNF-037 | [Convergent](entries/convergent.md) | topological space | e.g. 1/n→0 |
| MCNF-038 | [Oscillatory](entries/oscillatory.md) | sequences | e.g. (-1)^n |
| MCNF-039 | [Infinitesimal](entries/infinitesimal.md) | non-Archimedean field or germs | ε in chosen model |
| MCNF-040 | [Transfinite](entries/transfinite.md) | ordinals or cardinals | ω or ℵ₀ |
| MCNF-041 | [Overflow](entries/overflow.md) | finite numeric format | overflow result/exception |
| MCNF-042 | [Underflow](entries/underflow.md) | finite numeric format | subnormal or zero possible |
| MCNF-043 | [Deadlock](entries/deadlock.md) | process graph | wait graph |
| MCNF-044 | [Livelock](entries/livelock.md) | transition system | trajectory |
| MCNF-045 | [Timeout](entries/timeout.md) | clock and budget | elapsed time and limit |
| MCNF-046 | [Exception](entries/exception.md) | Except E D | type and details |
| MCNF-047 | [Uninitialized](entries/uninitialized.md) | variable state | uninitialized state |
| MCNF-048 | [NotImplemented](entries/notimplemented.md) | interface | operation contract |
| MCNF-049 | [NotApplicable](entries/notapplicable.md) | applicability predicate | reason |
| MCNF-050 | [NaT](entries/nat.md) | temporal data | typed absence |
| MCNF-051 | [Censored](entries/censored.md) | statistical observation | interval or censoring region |
| MCNF-052 | [Redacted](entries/redacted.md) | data | authorized metadata |
| MCNF-053 | [Ambiguous](entries/ambiguous.md) | interpretation set | set of candidates |
| MCNF-054 | [Uncertain](entries/uncertain.md) | probability or interval | distribution or set |
| MCNF-055 | [Approximate](entries/approximate.md) | metric space | error d(x,xhat) |
| MCNF-056 | [Exact](entries/exact.md) | specified domain | e.g. 1/3 in ℚ |
| MCNF-057 | [Residual](entries/residual.md) | linear equations | residual vector |
| MCNF-058 | [Remainder](entries/remainder.md) | Euclidean division | 17 mod 5=2 |
| MCNF-059 | [Boundary](entries/boundary.md) | topological space | boundary set |
| MCNF-060 | [Limit](entries/limit.md) | filters | lim sin(t)/t=1 |
| MCNF-061 | [Discontinuous](entries/discontinuous.md) | topological function | e.g. jump |
| MCNF-062 | [Degenerate](entries/degenerate.md) | matrices or forms | det A=0 for square singular matrix |
| MCNF-063 | [Nilpotent](entries/nilpotent.md) | ring | nilpotence index |
| MCNF-064 | [Idempotent](entries/idempotent.md) | semigroup | 0 or 1 in a field |
| MCNF-065 | [Absorbing](entries/absorbing.md) | binary operation | 0 for ring multiplication |
| MCNF-066 | [Identity](entries/identity.md) | monoid | 0 additive or 1 multiplicative |
| MCNF-067 | [Kernel](entries/kernel.md) | linear map | subspace |
| MCNF-068 | [Vacuum](entries/vacuum.md) | quantum state space | not necessarily zero energy |
| MCNF-069 | [GroundState](entries/groundstate.md) | Hamiltonian | inf spectrum when attained |
| MCNF-070 | [Superposition](entries/superposition.md) | Hilbert space | vector |
| MCNF-071 | [Collapse](entries/collapse.md) | measurement model | conditional state |
| MCNF-072 | [Entangled](entries/entangled.md) | tensor product | entanglement measure relative to model |
| MCNF-073 | [Horizon](entries/horizon.md) | causal geometry | 2GM/c² in Schwarzschild |
| MCNF-074 | [Critical](entries/critical.md) | differentiable function | critical set |
| MCNF-075 | [Bifurcation](entries/bifurcation.md) | parameterized dynamics | critical parameter |
| MCNF-076 | [Attractor](entries/attractor.md) | dynamical system | 0 for x'=-x |
| MCNF-077 | [Repeller](entries/repeller.md) | dynamical system | 0 for x'=x |
| MCNF-078 | [Chaotic](entries/chaotic.md) | dynamical system | model-dependent |
| MCNF-079 | [Top](entries/top.md) | ordered domain | ⊤ |
| MCNF-080 | [FixedPoint](entries/fixedpoint.md) | map f | 2 for f(x)=x/2+1 |
| MCNF-081 | [NULL^+](entries/null--plus.md) | positive real germs at t→0+ | lim 0; canonical representative t, order 1 |
| MCNF-082 | [NULL^-](entries/null---.md) | negative real germs | lim 0; order 1, negative sign |
| MCNF-083 | [NULL^0](entries/null--0.md) | ℝ | 0 exactly |
| MCNF-084 | [NULL^epsilon](entries/null--epsilon.md) | ℝ | interval (−10^-15,10^-15) |
| MCNF-085 | [NULL^pi](entries/null--pi.md) | real germs | lim 0; order π |
| MCNF-086 | [NULL^sqrt2](entries/null--sqrt2.md) | real germs | lim 0; order √2 |
| MCNF-087 | [NULL^complex](entries/null--complex.md) | complex germs | lim 0; direction θ |
| MCNF-088 | [NULL^oscillatory](entries/null--oscillatory.md) | real germs | lim 0; changing sign |
| MCNF-089 | [NULL^Fibonacci](entries/null--fibonacci.md) | sequences | lim 0 |
| MCNF-090 | [NULL^factorial](entries/null--factorial.md) | sequences | lim 0 |
| MCNF-091 | [NULL^root](entries/null--root.md) | terminal certificate | not issued in source snapshot |
| MCNF-092 | [NULL^closure](entries/null--closure.md) | propositions | proof of C conditional on premises |
| MCNF-093 | [NULL^hash](entries/null--hash.md) | Elyon certificate | not issued |
| MCNF-094 | [NULL^Pprev](entries/null--pprev.md) | Collatz cyclic distribution | n=2: (1/3,2/3); n=1 no predecessor |
| MCNF-095 | [NULL^specPrev](entries/null--specprev.md) | discrete Fourier | n=2, ξ=1: −1/2+i√3/6 |
| MCNF-096 | [NULL^spec](entries/null--spec.md) | discrete Fourier | exact cyclotomic sum |
| MCNF-097 | [NULL^dump](entries/null--dump.md) | filesystem | path or explicit no-output policy |
| MCNF-098 | [NULL^allocation](entries/null--allocation.md) | memory | failure with size and context |
| MCNF-099 | [NULL^channel](entries/null--channel.md) | hardware channels 1..54 | no such channel |
| MCNF-100 | [NULL^regex](entries/null--regex.md) | regex | explicit no-match |
| MCNF-101 | [NULL^execution](entries/null--execution.md) | notebook | execution not recorded |
| MCNF-102 | [NULL^0/0](entries/null--0-over-0.md) | real germs | all real limits possible and signed divergence possible |
| MCNF-103 | [NULL^a/0](entries/null--a-over-0.md) | ℝ | undefined; lateral limits differ |
| MCNF-104 | [None^tau](entries/none--tau.md) | stopping functional | trajectory-dependent |
| MCNF-105 | [None^eps0](entries/none--eps0.md) | regularity threshold | 3/5 calibration, rigidity open |
| MCNF-106 | [None^phi](entries/none--phi.md) | normalization | 3/5 reference; not universal |
| MCNF-107 | [None^limit](entries/none--limit.md) | ZeroPath | depends on path |
| MCNF-108 | [None^g](entries/none--g.md) | acceleration | depends on field and units |
| MCNF-109 | [None^sqrt](entries/none--sqrt.md) | radical | set depends on domain |
| MCNF-110 | [None^pi](entries/none--pi.md) | intervals | intersection {π}; proposed model |
| MCNF-111 | [NaN^0/0](entries/nan--0-over-0.md) | IEEE and germs | NaN; path-dependent limit |
| MCNF-112 | [NaN^a/0](entries/nan--a-over-0.md) | M-Core ratio policy | NaN by legacy policy; IEEE may produce infinity |
| MCNF-113 | [NaN^sqrtminus1](entries/nan--sqrtminus1.md) | ℝ or ℂ | principal complex root i, no real root |
| MCNF-114 | [NaN^inf/inf](entries/nan--inf-over-inf.md) | germs | path-dependent |
| MCNF-115 | [NaN^inf-inf](entries/nan--inf-inf.md) | germs | path-dependent |
| MCNF-116 | [NaN^0inf](entries/nan--0inf.md) | germs | path-dependent |
| MCNF-117 | [NaN^Mn](entries/nan--mn.md) | Collatz Fourier | M₁=1/√3; expression uses abs(φ_n(ξ)) |
| MCNF-118 | [NaN^quiet](entries/nan--quiet.md) | IEEE binary64 | 2^52 bit patterns including sign |
| MCNF-119 | [NaN^signaling](entries/nan--signaling.md) | IEEE binary64 | 2^52−2 patterns |
| MCNF-120 | [Zero^+0.0](entries/zero--plus0-0.md) | IEEE binary64 | 0x0000000000000000 |
| MCNF-121 | [Zero^-0.0](entries/zero---0-0.md) | IEEE binary64 | 0x8000000000000000 |
| MCNF-122 | [Undefined^log0](entries/undefined--log0.md) | ℝ | undefined; right limit −∞ |
| MCNF-123 | [Undefined^derivative](entries/undefined--derivative.md) | ℝ | left −1; right +1 |
| MCNF-124 | [Sorry^tail](entries/sorry--tail.md) | ActualNS G1c | open; δ_tail<1−γ and a_tail∈L¹ |
| MCNF-125 | [Sorry^absorption](entries/sorry--absorption.md) | ActualNS G1b | open target; γ<1,b∈L¹ |
| MCNF-126 | [Sorry^evolution](entries/sorry--evolution.md) | ActualNS G1a | open target |
| MCNF-127 | [Sorry^integrability](entries/sorry--integrability.md) | ActualNS G1d | conditional ∫a≤C_*E₀/(2ν) |
| MCNF-128 | [Sorry^rigidity](entries/sorry--rigidity.md) | M-Core A4 | not established |
| MCNF-129 | [Sorry^RH](entries/sorry--rh.md) | Riemann | O1m open in snapshot |
| MCNF-130 | [Sorry^Beal](entries/sorry--beal.md) | Beal | O2 open in snapshot |
| MCNF-131 | [Sorry^NS](entries/sorry--ns.md) | Navier–Stokes | O3 open in snapshot |
| MCNF-132 | [Sorry^PNP](entries/sorry--pnp.md) | P vs NP | O4 open in snapshot; growth dominance alone insufficient |
| MCNF-133 | [Sorry^Hodge](entries/sorry--hodge.md) | Hodge | O5 open in snapshot |
| MCNF-134 | [Sorry^BSD](entries/sorry--bsd.md) | BSD | O6,O7 open in snapshot |
| MCNF-135 | [Sorry^Ax](entries/sorry--ax.md) | Lean | uncertified proof term |
| MCNF-136 | [Admit^conditional](entries/admit--conditional.md) | context Γ | conditional obligation |
| MCNF-137 | [Admit^transitive](entries/admit--transitive.md) | proof DAG | set of premises |
| MCNF-138 | [Admit^Coq](entries/admit--coq.md) | Coq | unproved declaration |
| MCNF-139 | [Oops^Isabelle](entries/oops--isabelle.md) | Isabelle | abandoned attempt |
| MCNF-140 | [Oops^timeout](entries/oops--timeout.md) | proof search | search state |
| MCNF-141 | [Indeterminate^0^0](entries/indeterminate--0--0.md) | positive germs | exp(lim g log f) if exists |
| MCNF-142 | [Indeterminate^1^inf](entries/indeterminate--1--inf.md) | positive germs | exp(lim g log f) if exists |
| MCNF-143 | [Indeterminate^inf^0](entries/indeterminate--inf--0.md) | positive germs | exp(lim g log f) if exists |
| MCNF-144 | [Infinity^+](entries/infinity--plus.md) | extended reals | +∞ |
| MCNF-145 | [Infinity^-](entries/infinity---.md) | extended reals | −∞ |
| MCNF-146 | [Singular^pole](entries/singular--pole.md) | meromorphic functions | pole of order m |
| MCNF-147 | [Singular^removable](entries/singular--removable.md) | punctured disk | extension by limit |
| MCNF-148 | [Singular^essential](entries/singular--essential.md) | holomorphic functions | essential singularity |
