"""Exact rational counterexample/parameter search, not a Lean proof."""
from fractions import Fraction as Q
from itertools import product
import json
grid = [Q(i,j) for i in range(-12,13) for j in range(1,5)]
grid = sorted(set(grid))
# Original scale C*s >= 1/e for all s<=s0 with C>=0.
# e=1; s=min(s0,0) witnesses failure.
failures = []
for c,s0 in product([v for v in grid if v>=0],grid):
    s = min(s0,Q(0))
    assert s <= s0 and c*s < 1
    failures.append((c,s0,s))
# Corrected C/s >= 1/e on 0<s<=s0=C*e.
valid = 0
for c,e in product([v for v in grid if v>0], repeat=2):
    s0=c*e
    for cross in (Q(1),Q(1,2),Q(1,10)):
        s=s0*cross
        assert 0<s<=s0 and c/s>=1/e
        valid+=1
# original abstract "ZetaZero" checks strip and positive imaginary part only.
z1=(Q(1,2),Q(1)); z2=(Q(3,4),Q(1))
assert all(0<r<1 and im>0 for r,im in (z1,z2))
assert z1[1]==z2[1] and z1[0]==Q(1,2)<z2[0]
norm1sq=sum(t*t for t in z1); norm2sq=sum(t*t for t in z2)
# For difference of real parts 1/4, the fourth power of magnitude ratio
# is y * (||z1||²/||z2||²)^2. Exact arithmetic.
crossing=(norm2sq/norm1sq)**2
assert crossing==Q(25,16)
for y in range(2,1001):
    assert Q(y)/crossing>1
assert Q("0.2")!=Q("1.0")
result={"scale_original_counterexamples_grid":len(failures),"inverse_scale_valid_grid":valid,
        "model_points":[[str(t) for t in z] for z in (z1,z2)],
        "squared_norms":[str(norm1sq),str(norm2sq)],"model_magnitude_crossing":str(crossing),
        "tested_integer_y":999,"fixed_QCD_scale":str(Q("0.2")),"requested_scale":"1",
        "scope":"finite exact rational search only; candidate points do not assert zeta vanishing"}
print(json.dumps(result,indent=2))
