"""Independent JSON entry point for exact specialized SGD generators."""
import argparse
import json
import sys
from .hodge import analyze_hodge
from .bsd import analyze_primary, normalize_selmer
from .pnp import analyze_circuit, compare_circuits, verify_sat_claim, analyze_native_cnf


def run(request):
    if not isinstance(request,dict) or not isinstance(request.get("family"),str):
        raise ValueError("request must be an object with family")
    family=request["family"].lower()
    if family=="hodge":
        return analyze_hodge(request["cycles"],request["target"],hodge_basis=request.get("hodge_basis"))
    if family=="bsd":
        p=request["p"]
        if "normalized_cardinalities" in request:
            if any(k in request for k in ("selmer_cardinalities","mw_quotient_cardinalities")):
                raise ValueError("provide either normalized or raw cardinalities, not both")
            counts=request["normalized_cardinalities"]
        else:
            counts=normalize_selmer(p,request["selmer_cardinalities"],request["mw_quotient_cardinalities"])
        r=analyze_primary(p,counts)
        if "selmer_cardinalities" in request:
            r["raw_selmer_cardinalities"]=request["selmer_cardinalities"]
            r["mw_quotient_cardinalities"]=request["mw_quotient_cardinalities"]
        return r
    if family=="pnp":
        n=request["n_variables"]
        bound=request.get("max_variables",16)
        if "cnf" in request:
            return analyze_native_cnf(request["cnf"],n,bound)
        if "left" in request or "right" in request:
            return compare_circuits(request["left"],request["right"],n,bound)
        if "claimed_sat" in request:
            return verify_sat_claim(request["circuit"],n,request["claimed_sat"],bound)
        return analyze_circuit(request["circuit"],n,bound)
    raise ValueError("unknown family: expected Hodge, BSD, or PNP")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("request",nargs="?",help="JSON input file (stdin if omitted)")
    args=ap.parse_args()
    try:
        if args.request:
            with open(args.request,encoding="utf-8") as f:
                request=json.load(f)
        else:
            request=json.load(sys.stdin)
        print(json.dumps(run(request),indent=2,allow_nan=False))
        return 0
    except (ValueError,KeyError,TypeError,ArithmeticError) as err:
        print(json.dumps({"status":"INVALID_OR_UNVERIFIED_INPUT","reason":str(err),"terminal_discharge":False}),file=sys.stderr)
        return 2

if __name__=="__main__":
    sys.exit(main())
