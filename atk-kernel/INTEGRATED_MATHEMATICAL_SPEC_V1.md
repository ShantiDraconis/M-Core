# M-Core — Integrated mathematical specification V1
Status: adopted research specification; implementation partial; no terminal proof claimed.
The classical statements are external fidelity targets, not restrictions on internal mathematical invention.

Each system E_i consists of domain D, structured number classes N, laws L, operators O, vectors V, invariants I, determined parameters Theta, residuals R, witness producers T, consumers C. Every parameter records domain, exact expression, bounds, orientation, dependencies and evidence. Unknown values remain explicitly unresolved. Exact zero is distinguished from oriented infinitesimals. Equivalence classes share obligations only after both transport directions are proved. A producer must not depend on its own target.

## RH
D: complex zeta zeros and Hilbert approximation. N: real, complex, hyperreal. L: projection and exact compression. O: projection, relative loss, arithmetic correlation. V: residual and coefficient sequences. I: nonnegativity, antitonicity. Theta: a_n=1 if D_n=0, otherwise 1-D_(n+1)/D_n; e_n=0; A_N=sum a_n. R: inf D_N. T: independent divergence of A_N. C: Baez-Duarte bridge and original RH consumer.
## Beal
D: positive integer bases and exponents >2. N: naturals, valuations, finite residue rings. L: prime factorization, power identities. O: support intersection, exponent reduction, modular exclusion. V: valuations at primes. I: primitive gcd. Theta: exact valuations and exponent factors. R: primitive solutions A^x+B^y=C^z. T: universal exclusion. C: original Beal witness consumer.
## NS
D: admissible 3D incompressible initial data and solutions. N: real, extended nonnegative real, function spaces. L: energy and enstrophy identities. O: curl, strain, spectral projection. V: velocity, pressure, vorticity. I: divergence-free, energy balance. Theta: viscosity, dissipation, stretching integrals. R: global regularity failure. T: independent continuation control. C: original NS consumer.
## PNP
D: finite binary inputs and uniform machines. N: natural runtimes, extended growth rates. L: correctness and polynomial reductions. O: verifier, solver, reduction. V: input, computation trace, runtime. I: semantic correctness. Theta: machine-dependent worst-case time and growth exponent. R: existence of correct polynomial SAT solver. T: either constructive solver or universal exclusion. C: Cook-Levin and matching P=NP or P!=NP consumer; existing terminal chooses latter.
## Hodge
D: smooth projective complex varieties, rational Hodge classes. N: rational and complex vector spaces. L: cycle class and Hodge decomposition. O: cycle map, quotient. V: cohomology classes. I: Hodge type. Theta: dimension and image rank. R: quotient of rational Hodge classes by algebraic cycle image. T: universal surjectivity. C: faithful Hodge model and original consumer.
## BSD
D: elliptic curves over Q. N: rational points, real/complex analytic values, arithmetic groups. L: Mordell-Weil, L-function and leading coefficient relations. O: height pairing, rank, Selmer and local factors. V: arithmetic and analytic invariants. I: isomorphism invariance. Theta: ranks, regulator, periods, Tamagawa factors, torsion and Sha. R: rank difference and strong formula defect. T: rank equality, finiteness and leading coefficient identity. C: original BSD consumer.
## YM
D: compact simple gauge groups and faithful nontrivial four-dimensional continuum QFT. N: real, complex, spectral measures. L: gauge invariance, OS reconstruction. O: curvature, renormalization, Hamiltonian. V: fields and correlations. I: positivity and symmetry. Theta: continuum scale and spectral gap. R: construction failure or lack of positive gap. T: faithful continuum construction and uniform positive physical gap. C: original ClayYM consumer.
## Global integration
Reuse proved laws only with typed hypotheses and domain transports. Exact terminal witnesses feed existing TerminalWitnesses.terminalExact. No claim that a definition, equivalence or finite experiment proves an open producer. Ledger debits require replay, axiom audit and independent certificate. No merge or deployment authorized by this specification.
