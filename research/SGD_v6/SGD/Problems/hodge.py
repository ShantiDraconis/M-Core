"""SGD Hodge: exact rational linear algebra on the supplied cycle span.
No assertion that a supplied cycle family exhausts all algebraic cycles.
All outputs are exact fractions serialized as strings.
"""
from fractions import Fraction
from typing import Sequence


def _q(x):
    if isinstance(x,bool) or not isinstance(x,(int,str,Fraction)):
        raise ValueError("rational inputs must be integer, Fraction, or rational string")
    try:
        return Fraction(x)
    except (ValueError,ZeroDivisionError) as err:
        raise ValueError("invalid rational input") from err


def _dot(a,b):
    return sum((x*y for x,y in zip(a,b)),Fraction(0))


def _vec(v):
    return [str(x) for x in v]


def _solve(columns,target):
    m,n=len(target),len(columns)
    # [cycle matrix | target], tracked by left multiplication of E.
    a=[[columns[j][i] for j in range(n)]+[target[i]] for i in range(m)]
    e=[[Fraction(i==j) for j in range(m)] for i in range(m)]
    pivots=[]
    row=0
    for j in range(n):
        k=next((i for i in range(row,m) if a[i][j]),None)
        if k is None:
            continue
        a[row],a[k]=a[k],a[row]
        e[row],e[k]=e[k],e[row]
        p=a[row][j]
        a[row]=[v/p for v in a[row]]
        e[row]=[v/p for v in e[row]]
        for i in range(m):
            if i!=row and a[i][j]:
                p=a[i][j]
                a[i]=[x-p*y for x,y in zip(a[i],a[row])]
                e[i]=[x-p*y for x,y in zip(e[i],e[row])]
        pivots.append(j)
        row+=1
        if row==m:
            break
    quotient=e[row:]
    residual=[a[i][n] for i in range(row,m)]
    # These are all coordinate functionals of the quotient V/span(cycles).
    bad=next((i for i,r in enumerate(residual) if r),None)
    free=[j for j in range(n) if j not in pivots]
    kernel=[]
    for j in free:
        v=[Fraction(0)]*n
        v[j]=Fraction(1)
        for i,k in enumerate(pivots):
            v[k]=-a[i][j]
        kernel.append(v)
    r={"rank":row,"nullity":n-row,"quotient_dimension":m-row,
       "pivot_columns":pivots,"quotient_functionals":[_vec(v) for v in quotient],
       "quotient_coordinates":_vec(residual),
       "cycle_relation_basis":[_vec(v) for v in kernel],
       "row_transform":[_vec(v) for v in e],
       "rref_augmented":[_vec(v) for v in a]}
    # Replay witnesses independently against unmodified input.
    for v in kernel:
        if any(_dot(v,[c[i] for c in columns]) for i in range(m)):
            raise ArithmeticError("kernel reconstruction failure")
    if any(_dot(l,c) for l in quotient for c in columns):
        raise ArithmeticError("quotient functional does not annihilate input")
    if bad is None:
        coeff=[Fraction(0)]*n
        for i,k in enumerate(pivots):
            coeff[k]=a[i][n]
        rebuilt=[_dot(coeff,[c[i] for c in columns]) for i in range(m)]
        if rebuilt!=target:
            raise ArithmeticError("reconstruction failed")
        r.update(status="RECONSTRUCTED_IN_SUPPLIED_SPAN",coefficients=_vec(coeff),
                 reconstructed_class=_vec(rebuilt),separator=None)
    else:
        sep=[x/residual[bad] for x in quotient[bad]]
        if _dot(sep,target)!=1 or any(_dot(sep,c) for c in columns):
            raise ArithmeticError("separator failed")
        r.update(status="OBSTRUCTION_TO_SUPPLIED_SPAN",coefficients=None,
                 reconstructed_class=None,separator=_vec(sep),
                 separator_on_target="1",separator_on_cycles=["0"]*n)
    return r


def analyze_hodge(cycles: Sequence[Sequence], target: Sequence, *, hodge_basis=None):
    """Columns are cycle classes in an explicit Q^m coordinate system.

    Optionally supply an independent basis of the Hodge subspace. Then all
    supplied cycles and the target must lie in its span; quotient dimension
    is computed inside that subspace, not the full ambient coordinates.
    """
    target=list(map(_q,target))
    columns=[list(map(_q,c)) for c in cycles]
    m=len(target)
    if any(len(c)!=m for c in columns):
        raise ValueError("inconsistent ambient dimensions")
    r=_solve(columns,target)
    r.update(ambient_dimension=m,cycle_count=len(columns),
             input_cycles=[_vec(c) for c in columns],input_class=_vec(target),
             quotient_scope="SUPPLIED_AMBIENT_Q_VECTOR_SPACE",
             terminal_discharge=False,all_algebraic_cycles_exhausted=False)
    if hodge_basis is not None:
        basis=[list(map(_q,b)) for b in hodge_basis]
        if any(len(b)!=m for b in basis):
            raise ValueError("Hodge basis has wrong ambient dimension")
        br=_solve(basis,target)
        if br["rank"]!=len(basis):
            raise ValueError("supplied Hodge basis is linearly dependent")
        if br["coefficients"] is None:
            raise ValueError("target is outside the supplied Hodge subspace")
        cs=[]
        for col in columns:
            cr=_solve(basis,col)
            if cr["coefficients"] is None:
                raise ValueError("a cycle lies outside the supplied Hodge subspace")
            cs.append(list(map(Fraction,cr["coefficients"])))
        inside=_solve(cs,list(map(Fraction,br["coefficients"])))
        r["ambient_quotient_dimension"]=r["quotient_dimension"]
        r["quotient_dimension"]=inside["quotient_dimension"]
        r["quotient_scope"]="SUPPLIED_HODGE_SUBSPACE"
        r["hodge_dimension"]=len(basis)
        r["hodge_basis"]=[_vec(b) for b in basis]
        r["hodge_coordinate_certificate"]=inside
    return r
