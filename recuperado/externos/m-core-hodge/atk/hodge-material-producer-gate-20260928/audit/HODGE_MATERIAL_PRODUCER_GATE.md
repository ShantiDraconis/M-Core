# Hodge MATERIAL_PRODUCER_GATE v1

## Existing structural facts

`HodgeSemanticData` is an abstract interface. The repository already contains
`ATK_HODGE_SEMANTIC_INTERFACE_COUNTERAUDIT.lean`, which constructs a legitimate
semantic implementation where Hodge classes exist but algebraic cycles do not.

`HodgeBridge` stores the full endpoint:

```lean
structure HodgeBridge (D : HodgeSemanticData) : Prop where
  surjective_on_hodge_classes : RationalHodgeConjecture D
```

Therefore `bridge_implies_hodge` is GREEN_TRANSPORT, not MATERIAL_GREEN.

Likewise `rationalHodge_iff_pointwise` is a valid definitional reduction, but does
not construct the missing algebraic-cycle realization.

## Material requirement

For standard concrete algebraic geometry, the producer must take a given rational
Hodge class and construct a rational algebraic cycle (or rational combination of
cycles) whose cycle class is that same class.

No supplied endpoint field, no arbitrary semantic implementation, and no
`rationalSpanOfCycles` predicate supplied without a concrete realization may count.

Current material status: OPEN_MATH.
