"""SGD PNP: exhaustive finite circuit semantics, not a universal lower bound.
Circuit syntax: input(index), const(value), not(arg), and/or(args=[left,right]).
Boolean assignments are enumerated lexicographically False < True.
"""
from itertools import product


def _compile(c,n):
    if not isinstance(c,dict):
        raise ValueError("each circuit node must be an object")
    op=c.get("op")
    if op=="input" and set(c)=={"op","index"}:
        i=c["index"]
        if type(i) is not int or i<0 or i>=n:
            raise ValueError("input index outside declared domain")
        return lambda a:a[i]
    if op=="const" and set(c)=={"op","value"}:
        v=c["value"]
        if type(v) is not bool:
            raise ValueError("constant must be boolean")
        return lambda a:v
    if op=="not" and set(c)=={"op","arg"}:
        f=_compile(c["arg"],n)
        return lambda a:not f(a)
    if op in ("and","or") and set(c)=={"op","args"}:
        args=c["args"]
        if not isinstance(args,list) or len(args)!=2:
            raise ValueError("and/or require exactly two child circuits")
        f,g=(_compile(x,n) for x in args)
        return (lambda a:f(a) and g(a)) if op=="and" else (lambda a:f(a) or g(a))
    raise ValueError("invalid circuit node")


def _domain(n,max_variables):
    if type(n) is not int or n<0 or type(max_variables) is not int or max_variables<0:
        raise ValueError("invalid finite variable domain")
    if n>max_variables:
        raise ValueError("enumeration exceeds requested exact variable budget; no truncation performed")
    return product((False,True),repeat=n)


def analyze_circuit(circuit,n_variables,max_variables=16):
    assignments=_domain(n_variables,max_variables)
    f=_compile(circuit,n_variables)
    table=[]
    first_yes=None
    first_no=None
    native_cnf=[]
    for a in assignments:
        v=f(a)
        table.append(v)
        if v and first_yes is None:
            first_yes=list(a)
        if not v:
            # One clause falsified exactly by this assignment, with the
            # polarity convention of ATK.ModeloPNP.Literal (Nat × Bool).
            native_cnf.append([[i,not bit] for i,bit in enumerate(a)])
            if first_no is None:
                first_no=list(a)
    count=sum(table)
    return {"status":"FINITE_SAT_WITNESS" if count else "FINITE_UNSAT_EXHAUSTIVE",
            "domain_variables":n_variables,"total_assignments":len(table),
            "satisfying_count":count,"rejecting_count":len(table)-count,
            "witness":first_yes,"rejecting_witness":first_no,"truth_table":table,
            "input_circuit":circuit,"native_cnf":native_cnf,"native_cnf_scope":"FINITE_TRUTH_TABLE_CNF_ONLY_NOT_POLYNOMIAL_REDUCTION","terminal_discharge":False,
            "universal_lower_bound_proved":False,
            "scope":"EXACT_FINITE_CIRCUIT_SEMANTICS"}


def compare_circuits(left,right,n_variables,max_variables=16):
    assignments=_domain(n_variables,max_variables)
    f,g=_compile(left,n_variables),_compile(right,n_variables)
    different=0
    witness=None
    first_values=None
    joint={"00":0,"01":0,"10":0,"11":0}
    for a in assignments:
        lv,rv=f(a),g(a)
        joint[str(int(lv))+str(int(rv))]+=1
        if lv!=rv:
            different+=1
            if witness is None:
                witness=list(a)
                first_values=(lv,rv)
    return {"status":"FINITE_EQUIVALENT" if not different else "FINITE_COUNTEREXAMPLE",
            "domain_variables":n_variables,"total_assignments":1<<n_variables,
            "joint_counts":joint,"disagreement_count":different,"counterexample":witness,
            "left_value":None if first_values is None else first_values[0],
            "right_value":None if first_values is None else first_values[1],
            "left_circuit":left,"right_circuit":right,
            "terminal_discharge":False,"universal_lower_bound_proved":False}


def verify_sat_claim(circuit,n_variables,claimed_sat,max_variables=16):
    if type(claimed_sat) is not bool:
        raise ValueError("claimed SAT result must be boolean")
    r=analyze_circuit(circuit,n_variables,max_variables)
    actual=r["satisfying_count"]>0
    r.update(status="FINITE_CLAIM_VERIFIED" if actual==claimed_sat else "FINITE_CLAIM_REFUTED",
             claimed_sat=claimed_sat,actual_sat=actual)
    return r


def analyze_native_cnf(cnf,n_variables,max_variables=16):
    """Count all assignments in the original domain using only occurring variables.

    Free coordinates are retained exactly as a Cartesian factor, not dropped.
    The budget applies to the number of distinct occurring indices, never to a
    truncated formula. This is exponential in that number, not a P/NP result.
    """
    if type(n_variables) is not int or n_variables < 0:
        raise ValueError('invalid native CNF variable domain')
    if not isinstance(cnf,list):
        raise ValueError('native CNF must be a list of clauses')
    support=set()
    for clause in cnf:
        if not isinstance(clause,list):
            raise ValueError('native CNF clause must be a list')
        for literal in clause:
            if not isinstance(literal,(list,tuple)) or len(literal)!=2:
                raise ValueError('native CNF literal must be [index, truthValue]')
            i,b=literal
            if type(i) is not int or not 0<=i<n_variables or type(b) is not bool:
                raise ValueError('literal outside native boundedCNF domain')
            support.add(i)
    active=sorted(support)
    k=len(active)
    assignments=_domain(k,max_variables)
    index={i:j for j,i in enumerate(active)}
    compressed=[[(index[i],b) for i,b in c] for c in cnf]
    count=0
    witness=None
    for v in assignments:
        if all(any(v[j]==b for j,b in c) for c in compressed):
            count+=1
            if witness is None:
                witness=[False]*n_variables
                for i,b in zip(active,v): witness[i]=b
    multiplicity=1<<(n_variables-k)
    return {'status':'FINITE_SAT_WITNESS' if count else 'FINITE_UNSAT_EXHAUSTIVE',
            'domain_variables':n_variables,'active_variables':active,
            'active_variable_count':k,'minimum_bound':active[-1]+1 if active else 0,
            'clause_count':len(cnf),'free_variable_count':n_variables-k,
            'free_assignments_per_active':multiplicity,'enumerated_assignments':1<<k,
            'support_satisfying_count':count,'satisfying_count':count*multiplicity,
            'rejecting_count':((1<<k)-count)*multiplicity,'total_assignments':1<<n_variables,
            'native_cnf':cnf,'compressed_cnf':compressed,'witness':witness,
            'scope':'EXACT_FINITE_NATIVE_CNF_SUPPORT_FACTOR','terminal_discharge':False,
            'universal_lower_bound_proved':False}
