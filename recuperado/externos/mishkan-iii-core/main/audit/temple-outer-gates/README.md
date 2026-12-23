# Temple Outer Gates — First Audit Cycle

Frozen parent:
`ef01bdb37185af62312436802507948028c9d150`

M-Core:
`f192c76808ae71a59730f31269fcb4c90b4951e8`

Scope:
- T0 integrity
- G1 through G8 outer gates
- adversarial rejection suite
- clean reproduction

This branch does not modify the certified Third Temple SHA and does not promote open mathematics.

## Expected positive run

```bash
python3 audit/temple-outer-gates/verify_outer_gates.py
cd audit/temple-outer-gates
lean TempleOuterGates.lean
python3 adversarial_tests.py
```

Expected adversarial cases are RED-by-design:
- `sorry`
- hidden `axiom`
- wrong source SHA
- quantifier swap
- historical mutation
- addition outside audit namespace
- skip G5

The overall CI is GREEN only when every negative fixture is correctly rejected.
