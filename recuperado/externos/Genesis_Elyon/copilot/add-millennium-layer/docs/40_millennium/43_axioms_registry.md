# Millennium Problems - Axioms Registry

## Overview

This document provides a complete registry of all axioms and assumptions used across the Millennium Problems formalization. This ensures full transparency and auditability.

## Framework Axioms (I-Framework)

### I : Type
**Source:** `Elyon.Millennium.Common.Assumptions`

**Description:** The I type represents 0/0 as a formal symbolic entity, extending classical mathematics with a new algebraic object for handling indeterminate forms.

**Status:** AXIOMATIC - Explicitly assumed

**Used By:**
- All IFramework modules
- Any module using I-algebra

**Justification:** Core axiom of the extended framework. Does not claim to be derivable from standard mathematics.

### I.zero_div_zero : ∃ (z : I), True
**Source:** `Elyon.Millennium.Common.Assumptions`

**Description:** Existence of at least one element in the I type representing the 0/0 indeterminate form.

**Status:** AXIOMATIC

**Used By:** IFramework modules

### lambda_J : I → Type
**Source:** `Elyon.Millennium.Common.Assumptions`

**Description:** Corrective operator λJ for handling symbolic collapse scenarios. Transforms I-symbolic objects when specific conditions are met.

**Status:** AXIOMATIC

**Used By:** IFramework modules

**Note:** Properties and behavior of λJ require further formalization.

## Classical Logic Axioms

### propext : (a ↔ b) → (a = b)
**Source:** Lean core

**Description:** Propositional extensionality - equivalent propositions are equal.

**Status:** Standard Lean axiom

**Used By:** All classical modules

### Classical.choice
**Source:** Lean.Classical

**Description:** Axiom of choice in classical logic.

**Status:** Standard mathematical axiom

**Used By:** 
- Classical.lean modules
- Any module using classical reasoning

### Quot.sound
**Source:** Lean core

**Description:** Quotient types respect the equivalence relation.

**Status:** Standard Lean axiom

**Used By:** Modules using quotient types

## Mathematical Structure Axioms

### Complex Numbers

#### Complex : Type
**Source:** Interface in problem Spec modules

**Description:** Complex number type (placeholder until Mathlib integration).

**Status:** Interface axiom

**Future:** Replace with Mathlib.Data.Complex

**Used By:** Riemann Hypothesis

#### Complex.re, Complex.im, Complex.mk
**Source:** Interface in Riemann.Spec

**Description:** Real part, imaginary part, and constructor for complex numbers.

**Status:** Interface axioms

### Riemann Zeta Function

#### zeta : Complex → Complex
**Source:** Riemann.Spec

**Description:** The Riemann zeta function.

**Status:** Interface axiom (requires full formalization)

**Used By:** Riemann Hypothesis

#### zeta_analytic_continuation : True
**Source:** Riemann.Spec

**Description:** Zeta function extends analytically to ℂ \ {1}.

**Status:** Known result, stated as axiom pending formalization

#### zeta_functional_equation : ∀ (s : Complex), True
**Source:** Riemann.Spec

**Description:** Functional equation relating ζ(s) and ζ(1-s).

**Status:** Known result, stated as axiom pending formalization

### Computational Complexity

#### P_subset_NP : P.problems ⊆ NP.problems
**Source:** PvsNP.Spec

**Description:** Every problem in P is also in NP (obvious inclusion).

**Status:** Known result, stated as axiom (trivial to prove with full formalization)

**Used By:** P vs NP

#### SAT_is_NP_complete : True
**Source:** PvsNP.Spec

**Description:** Cook-Levin theorem - SAT is NP-complete.

**Status:** Major known result, stated as axiom pending formalization

### PDE and Functional Analysis

#### NavierStokes3D : PDESolution
**Source:** NavierStokes.Spec

**Description:** 3D Navier-Stokes equations as PDE interface.

**Status:** Interface axiom (requires extensive PDE formalization)

**Used By:** Navier-Stokes problem

### Quantum Field Theory

#### YangMillsTheory : QuantumFieldTheory
**Source:** YangMillsMassGap.Spec

**Description:** Yang-Mills gauge theory in 4D.

**Status:** Interface axiom (QFT formalization is research-level)

**Used By:** Yang-Mills Mass Gap

### Algebraic Geometry

#### EllipticCurveRational : EllipticCurve
**Source:** BirchSwinnertonDyer.Spec

**Description:** Elliptic curves over rationals.

**Status:** Interface axiom (algebraic geometry formalization ongoing)

**Used By:** Birch and Swinnerton-Dyer

#### ProjectiveVariety : Type
**Source:** HodgeConjecture.Spec

**Description:** Projective algebraic varieties.

**Status:** Interface axiom

**Used By:** Hodge Conjecture

## Assumption Contexts

Each problem module declares an AssumptionContext tracking which axioms are used:

### I-Framework Context
```lean
{ usesIFramework := true
, usesClassical := false
, additionalAxioms := []
, libraryDependencies := []
}
```

### Classical Context
```lean
{ usesIFramework := false
, usesClassical := true
, additionalAxioms := []
, libraryDependencies := ["Complex Analysis", "..."]
}
```

## External Repository Axioms

### From shantidraconis/universe-0-0
- I type definition and properties
- λJ operator specification
- Symbolic computation rules

**Status:** Referenced but not yet integrated

### From shantidraconis/millennium
- Official Clay Institute problem statements
- Historical results and known lemmas

**Status:** Referenced but not yet integrated

## Formalization Gaps

Known areas where axioms are placeholders for future formalization:

1. **Complex Analysis** - Partial in Mathlib, needs extension
2. **PDE Theory** - Minimal formalization available
3. **Quantum Field Theory** - No formalization exists
4. **Advanced Algebraic Geometry** - Growing but incomplete

See `docs/40_millennium/40_overview.md` for detailed gap analysis.

## Audit Trail

All axiom usage is tracked via:
- `AssumptionContext` in each module
- `AuditCertificate` in Solution structures
- `ClayReport` aggregated axiom list

Run `lake build` to verify all axiom declarations are type-correct.

## Consistency Considerations

### I-Framework Consistency
The I-framework axioms (I, zero_div_zero, lambda_J) extend standard mathematics. Their consistency relative to standard axioms is an open question and subject of ongoing research.

**Status:** Explicitly marked as additional assumptions in all audit trails.

### Classical Axioms
Standard classical logic axioms (choice, propext) are well-established and widely used in mathematics formalization.

**Status:** Standard assumptions, clearly documented.

## Last Updated

2026-01-11
