from .number_genesis import exact_fraction as F
def residual_vector(values):return tuple(F(x) for x in values)
def squared_energy(values):return sum((x*x for x in residual_vector(values)),F(0))
def joint_zero(values):return all(x==0 for x in residual_vector(values))

def block_dissipation(D0,captures,partition):
    """Exact finite loss product and rational upper bound D0/(1+sum C).
    A finite bound is NOT a proof of divergent capture in an infinite family.
    """
    d=F(D0);cs=tuple(F(c) for c in captures)
    if d<0 or any(not 0<=c<=1 for c in cs):raise ValueError("nonnegative defect and captures in [0,1]")
    if not partition or partition[0]!=0 or partition[-1]!=len(cs) or any(a>=b for a,b in zip(partition,partition[1:])):raise ValueError("invalid partition")
    defects=[d];bounds=[d];total=F(0);cur=d
    for c in cs:
        total+=c;cur*=1-c;defects.append(cur);bounds.append(d/(1+total))
        assert 0<=cur<=bounds[-1]
    return {"defects":defects,"rational_upper":bounds,"block_capture":[sum(cs[a:b],F(0)) for a,b in zip(partition,partition[1:])],"terminal_discharge":False}

def weighted_contraction(A,weights,defects,eta):
    from .operator_genesis import matrix,apply
    A=matrix(A);w=tuple(F(x) for x in weights);d=tuple(F(x) for x in defects);eta=F(eta)
    if len(A)!=len(w) or len(A[0])!=len(d) or len(w)!=len(d):raise ValueError("shape")
    if any(x<=0 for x in w) or any(x<0 for x in d) or any(x<0 for row in A for x in row) or not 0<=eta<=1:raise ValueError("positivity")
    cols=tuple(sum((w[i]*A[i][j] for i in range(len(w))),F(0)) for j in range(len(w)))
    if any(x>(1-eta)*y for x,y in zip(cols,w)):raise ValueError("weight contraction not established")
    nxt=apply(A,d);phi=sum((x*y for x,y in zip(w,d)),F(0));phin=sum((x*y for x,y in zip(w,nxt)),F(0));upper=(1-eta)*phi
    assert 0<=phin<=upper
    return {"next_defects":nxt,"weighted":phi,"next_weighted":phin,"upper":upper,"column_weights":cols,"terminal_discharge":False}
