"""Exact rational witnesses for the mathematical countermodels. Not a proof."""
from fractions import Fraction as Q
from itertools import product
import json
eps_grid=[Q(i,j) for i,j in product(range(1,26),range(1,21))]
def I(t): return Q(2)-t if t<1 else Q(2)
rows=[]
for e in eps_grid:
    d=min(e/2,Q(1,2)); t=1-d
    assert 0<=t<1 and I(t)!=1 and abs(I(t)-1)<e
    rows.append([str(e),str(t),str(I(t))])
for d in eps_grid:
    x1,x2,y1,y2=Q(0),d/2,d/4,d/4
    assert y1 and y2 and abs(x1-x2)<d and abs(y1-y2)<d
    assert abs(x1/y1-x2/y2)==2
# xi-model differs from constant 1 at one point only; exact strip coordinates.
# The actual Lebesgue-integral invariance is proven by Lean, not this grid.
points=[(Q(i,40),Q(j,20)) for i in range(1,40) for j in range(-40,41)]
zeros=[p for p in points if p==(Q(1,2),Q(0))]
assert len(zeros)==1 and all(s==Q(1,2) for s,t in zeros)
result={"noncollision_proximity_witnesses":len(rows),"uniform_division_counterexamples":len(eps_grid),
        "rf_model_grid_points":len(points),"rf_model_grid_zeros":[[str(x) for x in z] for z in zeros],
        "contradiction_at_y_nonzero":"quotient difference 2, tolerance 1",
        "scope":"rational search and abstract xi model, not actual zeta/NS numerical solutions"}
print(json.dumps(result,indent=2))
