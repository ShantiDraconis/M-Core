# BSD Realizable Producer — Prekernel Package

State: PREKERNEL_READY / OPEN_MATH
Branch: `atk/bsd-realizable-producer-20261003`

## Reused certified chain

- K8: exact rank equality target + fail-closed certificate firewall.
- K9: equality -> both rank inequalities; both directions -> equality.
- K10: rank equality iff the two directions.
- K12: `BSDRankPart` over `BSDArithmeticAnalyticData`.
- K13: exact open-core alias/consumer.
- K14: certified audit that the unresolved core cannot be promoted to a final proof certificate.

These are consumed by the new realizable-domain producer; none are reinterpreted as a BSD proof.

## New kernel objects

`RealizableEllipticCurveDomain`
- curve carrier;
- realizability predicate;
- Mordell-Weil rank;
- analytic order at one;
- exact refined-BSD proposition.

`RealizableBSDRankProducer D`
- one remaining universal rank inhabitant on the realizable domain.

`RealizableBSDRefinedProducer D`
- one remaining universal refined leading-coefficient inhabitant on the same domain.

`RealizableBSDProducer D`
- pair of those exact obligations.

The theorem

`nonempty_producer_iff_rank_and_refined`

proves the exact two-object min-cut. The assembly step adds no new mathematics.

## Forbidden promotions

The package contains no `axiom`, `sorry`, or `admit`.
The old unrestricted target
`forall d : BSDArithmeticAnalyticData, BSDRankPart d`
is not used as the terminal producer.
Finite or curve-specific evidence is not promoted universally.

## Remaining mathematical inhabitants

1. `Nonempty (RealizableBSDRankProducer D)`
2. `Nonempty (RealizableBSDRefinedProducer D)`

Until both are supplied for the genuine elliptic-curve domain:

`Nonempty (RealizableBSDProducer D) = OPEN_MATH`.

## Local kernel command

```bash
bash audit/bsd_realizable_producer_check.sh
```
