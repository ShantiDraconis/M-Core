#!/usr/bin/env python3
"""Dense R1+R2 -> R3 regulator promotion gate for 1933a1."""
R1_LOCAL_HEIGHTS_CERTIFIED=False
R2_BASIS_INDEX_CERTIFIED=False
BASIS_INDEX=None

def may_build_regulator():
    return R1_LOCAL_HEIGHTS_CERTIFIED and R2_BASIS_INDEX_CERTIFIED and isinstance(BASIS_INDEX,int) and BASIS_INDEX>=1

print("R1",R1_LOCAL_HEIGHTS_CERTIFIED)
print("R2",R2_BASIS_INDEX_CERTIFIED)
print("INDEX",BASIS_INDEX)
assert may_build_regulator(), "FAIL_CLOSED: R3 blocked until R1 heights and R2 basis index are independently certified"
