"""Seven executable specialist dispatches; finite inputs never certify universal roots."""
import argparse,json,sys
from fractions import Fraction
from SGD.Problems.hbp_cli import run as hbp
from SGD.Problems.ryn_cli import dispatch as ryn
from SGD.Problems.beal import exact_residual,prime_filter,precision_filter,strict_search
def run(request):
    f=request["family"].lower();data=request.get("input",request)
    if f in ("hodge","bsd","pnp"):result=hbp(dict(data,family=f))
    elif f=="riemann":result=ryn(request.get("operation","rh-gram"),data)
    elif f in ("yangmills","yang-mills"):result=ryn(request.get("operation","ym-gap"),data)
    elif f in ("navierstokes","navier-stokes"):result=ryn(request.get("operation","ns-modes"),data)
    elif f=="beal":
        if "tuple" in data:
            t=tuple(data["tuple"]);result={"tuple":t,"residual":exact_residual(*t),"prime_filter":prime_filter(*t),"precision_filter":precision_filter(*t)}
        else:result={"strict_candidate":strict_search(data["ab_bound"],data["c_bound"],tuple(data["exponents"]))}
    else:raise ValueError("unknown family")
    return {"family":f,"provenance":request.get("provenance","FINITE_EXPLORATORY_INPUT"),"result":result,"terminal_discharge":False}
def typed_json(x,path=()):
    if x is None:
        field=path[-1] if path else "root"
        reason={"witness":"NO_SAT_WITNESS_IN_ENUMERATED_FINITE_DOMAIN","counterexample":"NO_COUNTEREXAMPLE_IN_ENUMERATED_FINITE_DOMAIN","support_inf":"EMPTY_SUPPORT_NO_FINITE_INFIMUM_ASSIGNED","strict_candidate":"NO_CANDIDATE_IN_BOUNDED_SEARCH"}.get(field,"ABSENT_OR_NOT_APPLICABLE_IN_THIS_OUTPUT")
        return {"state":reason,"path":"/".join(map(str,path))}
    if isinstance(x,Fraction):return str(x)
    if isinstance(x,dict):return {k:typed_json(v,path+(k,)) for k,v in x.items()}
    if isinstance(x,(list,tuple)):return [typed_json(v,path+(i,)) for i,v in enumerate(x)]
    return x
def reject_float(s):raise ValueError("use exact rational string, not raw float")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("request",nargs="?");a=p.parse_args()
    try:
        with open(a.request) if a.request else sys.stdin as f:request=json.load(f,parse_float=reject_float)
        print(json.dumps(typed_json(run(request)),indent=2,allow_nan=False))
    except (ValueError,KeyError,TypeError) as e:
        print(json.dumps({"status":"INVALID_INPUT","reason":str(e),"terminal_discharge":False}),file=sys.stderr);sys.exit(2)
