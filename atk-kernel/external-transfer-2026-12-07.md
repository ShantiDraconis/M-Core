# External transfer audit — 2026-12-07

This is a literature/endpoint inventory, not a kernel certificate. No gate is promoted.

| Lane | External source | Scope | Remaining |
|---|---|---|---|
| RH | https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact | RH endpoint; Clay acknowledges formal proof announcement | integrated replay and statement/axiom audit |
| NS | https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538 ; https://github.com/mobiusresearch/navier-stokes-theorem-1-1/blob/main/verification/REPORT.md | forced breakdown C/D, reported independent checks | specific branch identity, replay; do not infer unforced A or not A |
| Poincare | https://arxiv.org/abs/2609.33842 ; https://github.com/frenzymath/Poincare-Conjecture/tree/1876d7dc2c85325a3f62ce9776af98f910c5db04 | 3D topological theorem, external verification reported | faithful target and replay |
| YM | https://github.com/yang-mills-group/YM ; https://alexisdpc.github.io/yang-mills/references/assessment-1-2026-11-10.pdf | existence and OS reconstruction; assessment reports no mass gap | match genuine theory, establish positive mass gap on SAME theory |
| PNP | https://github.com/openai/math/blob/main/history.md | VP != VNP, arithmetic complexity only | Boolean SAT decision, no transfer implied |
| Hodge | https://github.com/openai/math/tree/main/preprints/The-rational-Hodge-conjecture-for-CM-abelian-varieties-October-6-2026 | claimed CM abelian variety case | verify scope and proof, complement class |
| BSD | https://github.com/openai/math/tree/main/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026 | claimed full formula when some prime has Selmer corank <=1 | verify scope and proof, complement |
| Beal | https://www.bealbank.com/who-we-are/our-founder/the-beal-conjecture/ | open; partial exponent results only | residual primitive exclusion |

## Critical gate correction

Do not replace NS A by a bare disjunction A or B or C or D: such an aggregate may be a classical tautology without a selected solution branch. Likewise P=NP or P!=NP is excluded middle. Require a named branch with a proof of the specific faithful proposition, checked against an independent pinned statement. A branch identifier alone is not proof. See https://github.com/lean-dojo/LeanMillenniumPrizeProblems .

For YM, existence and gap must be established on one and the same nontrivial quantum theory for each admissible group. Independent existential witnesses cannot be joined without a compatibility theorem. The decomposition into existence and gap in this audit is a work split, not a theorem of independent existential conjunction.

For Hodge and BSD, partition by the exact domain of the external theorem and its complement; the claimed result must be checked before promotion. Withdrawn Hodge proofs are excluded (OpenAI history Oct 7). No claim of independent M-Core discovery or prize eligibility.

Clay update: https://www.claymath.org/news/millennium-prize-problems-update/ (2026-12-04).
FINAL_ROOT remains unverified. No workflow dispatched.
