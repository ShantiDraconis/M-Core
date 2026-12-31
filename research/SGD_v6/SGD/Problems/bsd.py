"""SGD BSD: exact finite-level arithmetic for a supplied p-primary profile.
Input normalized cardinalities are |Sel_{p^k}| / |E(Q)/p^k E(Q)|,
when the user independently establishes the corresponding exact sequence.
No finite prefix alone is a proof of finiteness or of the BSD conjecture.
"""
from math import isqrt


def _positive_integer(v,label):
    if type(v) is not int or v<1:
        raise ValueError(f"{label} must be a positive integer")
    return v


def _prime(p):
    _positive_integer(p,"p")
    if p<2 or any(p%d==0 for d in range(2,isqrt(p)+1)):
        raise ValueError("p must be prime")


def _power_exponent(p,n):
    _positive_integer(n,"cardinality")
    k=0
    while n%p==0:
        n//=p
        k+=1
    if n!=1:
        raise ValueError("cardinality is not an exact power of p")
    return k


def normalize_selmer(p,selmer_cardinalities,mw_quotient_cardinalities):
    """Normalize using explicitly supplied complete MW-quotient orders."""
    _prime(p)
    if len(selmer_cardinalities)!=len(mw_quotient_cardinalities):
        raise ValueError("one MW quotient cardinality is required per level")
    out=[]
    for s,m in zip(selmer_cardinalities,mw_quotient_cardinalities):
        _power_exponent(p,s)
        _power_exponent(p,m)
        q,r=divmod(s,m)
        if r or q<1:
            raise ValueError("MW quotient does not divide Selmer cardinality")
        out.append(q)
    return out


def analyze_primary(p,normalized_cardinalities):
    """Given orders at levels 1..K, compute e_k=log_p order and d_k=e_k-e_{k-1}.

    A consistent abelian p-primary torsion profile has d_k nonnegative and
    nonincreasing.  d_k-d_{k+1} gives exact multiplicity at length k below
    the last observed level; d_K counts unresolved factors reaching level K.
    """
    _prime(p)
    counts=list(normalized_cardinalities)
    if not counts:
        raise ValueError("at least one observed level is required")
    e=[0]+[_power_exponent(p,c) for c in counts]
    d=[b-a for a,b in zip(e,e[1:])]
    r={"prime":p,"observed_levels":len(counts),"normalized_cardinalities":[1]+counts,
       "exponents":e,"layer_dimensions":d,
       "universal_finitude_proved":False,"terminal_discharge":False,
       "semantics":"FINITE_PREFIX_OF_SUPPLIED_NORMALIZED_P_PRIMARY_PROFILE"}
    for k,v in enumerate(d,1):
        if v<0 or (k>1 and v>d[k-2]):
            r.update(status="INCONSISTENT_PRIMARY_PROFILE",
                     violation={"level":k,"dimension":v,"previous_dimension":d[k-2] if k>1 else None,
                                "reason":"NEGATIVE_LAYER" if v<0 else "INCREASING_LAYER"})
            return r
    K=len(d)
    mult={str(i):d[i-1]-d[i] for i in range(1,K)}
    # E(k)=sum multiplicity_j min(j,k) + unresolved_tail_dim*k.
    for k,ek in enumerate(e):
        if ek!=sum(int(v)*min(int(j),k) for j,v in mult.items())+d[-1]*k:
            raise ArithmeticError("primary-profile reconstruction failed")
    r.update(status="FINITE_PREFIX_STABILIZED" if d[-1]==0 else "FINITE_PREFIX_PERSISTENT",
             exact_multiplicities_below_last_level=mult,
             unresolved_tail_dimension=d[-1],observed_order=counts[-1],
             observed_order_exponent=e[-1],
             exponent_lower_bound=p**max([0]+[i for i,v in enumerate(d,1) if v>0]),
             first_observed_zero_layer=next((i for i,v in enumerate(d,1) if v==0),None),
             finite_level_reconstruction_verified=True,
             persistence_scope="ONLY_OBSERVED_LEVELS")
    return r
