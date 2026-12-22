from enum import IntEnum
class Truth(IntEnum):
    FALSE=0
    INDETERMINATE=1
    TRUE=2
def neg(a): return Truth(2-int(a))
def conj(a,b): return min(a,b)
def disj(a,b): return max(a,b)
def implies(a,b): return disj(neg(a),b)
def selftest():
    from itertools import product
    for a,b,c in product(Truth,repeat=3):
        assert neg(neg(a))==a
        assert neg(conj(a,b))==disj(neg(a),neg(b))
        assert conj(a,disj(b,c))==disj(conj(a,b),conj(a,c))
    return {"logic":"strong Kleene K3 (provisional adapter)","cases":27,"status":"PASS"}
