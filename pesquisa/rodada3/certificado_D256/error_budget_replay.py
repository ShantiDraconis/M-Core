from fractions import Fraction as F
L = F("62.52")
target = F("0.00823372")
reference = F("0.0082337180854519")
margin = target-reference
def error(g,b):
    return 2*b*L+g*L**2
old = error(F("4e-13"),F("1e-11"))
new = error(F("1e-13"),F("1e-11"))
assert old > margin
assert new < margin
print("old_error",old)
print("new_error",new)
print("remaining_margin",margin-new)
# Conditional budget only: actual matrix/vector enclosures and reference
# upper bound must be independently certified. This does not prove DN 256.
