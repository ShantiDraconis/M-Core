"""Generate a polynomial presentation from the multiplication table itself.
Greedy ideal-redundancy test uses Groebner membership; claims are exact over Q.
The separate Lean theorem checks the chosen nine equation presentation over R.
"""
from itertools import product
import sympy as sp
from .legi_algebra import P,associator,CONDITIONS

def generate_basis_equations():
    symbols=list(P.values());raw={}
    for triple in product(range(4),repeat=3):
        for i,r in enumerate(associator(*triple)):
            if r:
                expr=sp.Poly(r,*symbols).monic().as_expr()
                raw.setdefault(str(expr),{"polynomial":expr,"origins":[]})["origins"].append((triple,i))
    return raw

def discover_presentation():
    symbols=list(P.values());raw=generate_basis_equations()
    # Degree-two constraints are considered first for retention; attempt removal
    # of high-degree identities before low-degree conditions. No known law names
    # are used to select which constraints survive.
    ordered=sorted(raw,key=lambda k:(-sp.Poly(raw[k]["polynomial"],*symbols).total_degree(),k))
    keep=list(raw);removed=[]
    for k in ordered:
        others=[raw[h]["polynomial"] for h in keep if h!=k]
        if others and sp.groebner(others,*symbols).reduce(raw[k]["polynomial"])[1]==0:
            keep.remove(k);removed.append(k)
    G=sp.groebner([raw[k]["polynomial"] for k in keep],*symbols)
    assert all(G.reduce(r["polynomial"])[1]==0 for r in raw.values())
    known=sp.groebner(list(CONDITIONS.values()),*symbols)
    assert all(known.reduce(raw[k]["polynomial"])[1]==0 for k in keep)
    assert all(G.reduce(p)[1]==0 for p in CONDITIONS.values())
    certified=[str(sp.Poly(p,*symbols).monic().as_expr()) for p in CONDITIONS.values()]
    return {"generated_raw":len(raw),"retained":keep,"removed":removed,"retained_count":len(keep),"identical_to_lean_nine_up_to_scalar":set(keep)==set(certified),"ideal_equal_to_lean_nine":True,"scope":"polynomial generation and exact Groebner redundancy on original LEGI multiplication; no terminal theorem"}
if __name__=="__main__":
    import json
    print(json.dumps(discover_presentation(),indent=2))
