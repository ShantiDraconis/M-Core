#!/usr/bin/env python3
"""Exact JSON command-line interface. Usage: python cli.py <kind> input.json.
Read stdin by omitting input.json. Every Fraction is serialized as a canonical
string, never a floating approximation. Output includes original input.
"""
import argparse, hashlib, json, sys
from fractions import Fraction
from .specialized_ryn import (
 gram_compression,rh_residual_integral,FiniteSpectralMeasure,SpectralMode,
 ns_spectral_decomposition,ns_high_frequency_counterexample,ns_scalar_blowup_counterexample
)

def encode(x):
    if isinstance(x,Fraction):
        return str(x)
    raise TypeError(f"not JSON serializable: {type(x)}")

def dispatch(kind,d):
    if kind=="rh-gram":
        return gram_compression(d["gram"],d["target_inner_products"],d.get("target_norm_sq",1))
    if kind=="rh-integral":
        return rh_residual_integral(d["indices"],d["coefficients"],d["lower"],d.get("upper",1),
                                    max_segments=d.get("max_segments",100000))
    if kind=="ym-gap":
        s=FiniteSpectralMeasure(d["atoms"])
        e=d.get("exclude_zero_energy",False)
        result=s.check_gap(d["m"],e)
        if "scale" in d: result["polynomial_test"]=s.find_negative_q(d["m"],d["scale"],e,d.get("max_k",4096))
        return result
    if kind=="ns-modes":
        return ns_spectral_decomposition([SpectralMode(m["radius"],m["direction"],m["weight"]) for m in d["modes"]])
    if kind=="ns-hf":
        return ns_high_frequency_counterexample(d["N"])
    if kind=="ns-scalar":
        return ns_scalar_blowup_counterexample(d["h"])
    raise ValueError("unknown engine")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("kind",choices=("rh-gram","rh-integral","ym-gap","ns-modes","ns-hf","ns-scalar"))
    p.add_argument("input",nargs="?",type=argparse.FileType("r"),default=sys.stdin)
    a=p.parse_args()
    try:
        def no_float(token):
            raise ValueError("raw JSON floating-point token forbidden; use an exact rational string")
        d=json.load(a.input,parse_float=no_float)
        if not isinstance(d,dict): raise ValueError("JSON object required")
        result=dispatch(a.kind,d)
        canonical=json.dumps(result,sort_keys=True,separators=(",",":"),default=encode)
        payload={"schema":"shantidraconis.sgd.specialized-ryn.v6",
                 "engine":a.kind,"input":d,"result":result,
                 "result_sha256":hashlib.sha256(canonical.encode()).hexdigest(),
                 "proof_status":"EXACT_FINITE_COMPUTATION_NOT_TERMINAL_CERTIFICATE"}
        print(json.dumps(payload,indent=2,sort_keys=True,default=encode))
    except (ValueError,TypeError,KeyError,ZeroDivisionError) as ex:
        print(f"invalid input: {ex}",file=sys.stderr);return 2
    return 0

if __name__=="__main__": raise SystemExit(main())
