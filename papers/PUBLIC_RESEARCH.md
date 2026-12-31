# Shanti Draconis — Public Mathematical Research Library

An invitation to mathematicians, formal verification researchers and AI research teams to examine, reproduce and challenge the M-Core research programme.

## Read the research

- [Scientific library and build instructions](README.md)
- [FINAL_ROOT closure criterion](pdf/01-final-root.pdf)
- [Evidence vectors and Veritas](pdf/02-veritas.pdf)
- [Riemann criteria](pdf/03-rh-criteria.pdf)
- [Integrated research book (Portuguese)](pdf/04-livro.pdf)
- [Seven problem-specific manuscripts and sources](05-solucoes/)
- [Exact terminal obligations and conditional consumer](../atk-kernel/ATK/ClosedMathReal.lean)
- [Formal verification sources](../atk-kernel/)
- [Historical axiom audits](../atk-kernel/audits/)

## Scientific status

These are research drafts, not accepted journal publications. The existing library documents conditional reductions, verified intermediate results, refutations and unresolved obligations. No claim is made that any of the seven open problems has been solved. The library README records classical closure as 0/7 at its cited snapshot; consult the current registry for subsequent changes.

## Reproduction

From the repository root, run `cd papers && make` to build the existing papers. For formal verification, use the pinned Lean toolchain and Mathlib dependencies of the relevant Lake project. A successful editorial build is not a proof certificate.

## Collaboration

Independent verification, counterexamples, corrections and contributions are welcome through [GitHub issues](https://github.com/ShantiDraconis/M-Core/issues) and pull requests. Cite the exact commit and declaration when reporting a mathematical result.

No institutional partnership or endorsement is implied.
