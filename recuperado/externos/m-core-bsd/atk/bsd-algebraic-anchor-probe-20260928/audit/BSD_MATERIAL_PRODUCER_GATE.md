# BSD MATERIAL_PRODUCER_GATE v1

This gate separates structural/kernel success from mathematical production.

## MATERIAL lane

Accepted standard chain:

```
W : WeierstrassCurve ℚ
[W.IsElliptic]
W.toAffine.Point
AddCommGroup W.toAffine.Point
Module ℤ W.toAffine.Point
Module.rank ℤ W.toAffine.Point : Cardinal
```

The first independently missing obligation at the pinned mathlib revision is:

```
Module.Finite ℤ W.toAffine.Point
```

Run 36468406915 records the expected synthesis failure at precisely that type.

## Classification rule

A certificate may be GREEN while still having `material_producer = false`.
Only `MATERIAL_GREEN` may reduce the OPEN_MATH counter.

Automatic rejection conditions for this lane:

1. endpoint equality is supplied as a field and later projected;
2. a semantic invariant is supplied as an arbitrary function field;
3. `Module.Finite` is inserted by axiom, wrapper field, or hand-added global instance;
4. `Module.finrank` is presented as Mordell-Weil rank without finite generation in context;
5. a transport theorem is promoted to a theorem about standard BSD without a standard-object bridge.

Current status: `OPEN_MATH`.
