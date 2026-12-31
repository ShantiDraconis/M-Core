from itertools import product
def truth_models(n,implications):
    if n<0 or any(not(0<=a<n and 0<=b<n) for a,b in implications):raise ValueError("untyped finite proposition")
    return tuple(v for v in product((False,True),repeat=n) if all(not v[a] or v[b] for a,b in implications))
