# Sign Certificates

This directory contains interval arithmetic certificates proving the sign of C_R(t)
on specific intervals.

## Certificate Files

Each certificate is a JSON file with rigorous interval bounds.

## Naming Convention

```
cert_sign_CR_tmin_tmax_vN.json
```

Example:
```
cert_sign_CR_100.0_200.0_v1.json
```

## Certificate Schema

See documentation in `src/python/xi_trigidity/types.py` for `SignCertificate` dataclass.

## Verification

Certificates can be independently verified by:
1. Checking the SHA256 hash
2. Re-running with specified precision and backend
3. Verifying interval arithmetic computation

## See Also

- [Certified Numerics Documentation](../../docs/numerics/certified_pipeline.md)
- [Interval Arithmetic Guide](../../docs/numerics/interval_arithmetic.md)
