from fractions import Fraction as F
from pathlib import Path
rows = [line.split() for line in Path(__file__).with_name("coef_d6.txt").read_text().splitlines() if len(line.split()) == 2 and all(x.lstrip("-").isdigit() for x in line.split())]
assert [int(k) for k,n in rows] == list(range(1,257))
L = sum(F(abs(int(n)),10**6) for k,n in rows)
assert L == F("62.524101")
error = 2*F("1e-11")*L + F("4e-13")*L**2
margin = F("0.00823372")-F("0.0082337162774353")
assert error < margin
print(L,error,margin-error)
# Conditional on independent enclosures and certified reference upper bound.
