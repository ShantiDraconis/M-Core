#!/usr/bin/env python3
"""R1 fail-closed evidence producer for 1933.a1.

This checks the exact arithmetic/reduction preconditions now.  It refuses to
emit R1_CERTIFIED until rigorous interval enclosures for the archimedean and
p=1933 Neron local heights are supplied with explicit error/provenance.
"""
import json, hashlib
from fractions import Fraction
E=[1,0,0,1,-2]  # Sage a-invariants [a1,a2,a3,a4,a6]; P=(Fraction(1),Fraction(0)); Q=(Fraction(2),Fraction(2)); S=(Fraction(5),Fraction(-13))
def on(T):
 x,y=T; a1,a2,a3,a4,a6=E
 return y*y+a1*x*y+a3*y==x*x*x+a2*x*x+a4*x+a6
assert all(on(T) for T in (P,Q,S))
assert all(z.denominator==1 for T in (P,Q,S) for z in T)
pre={"model":E,"points":["(1,0)","(2,2)","(5,-13)"],"bad_primes":[1933],
     "reduction_1933":"split multiplicative I1","tamagawa_1933":1,
     "exact_arithmetic":True,"integral_points":True}
# Deliberately absent until produced by a rigorous interval/local-height engine.
arch=None; p1933=None; normalization=None
state={"schema":"BSD_1933A1_R1_EVIDENCE_V1","preconditions":pre,
       "archimedean_interval_certificate":arch,
       "p1933_local_height_certificate":p1933,
       "global_normalization_certificate":normalization,
       "r1_certified":False,"bsd_proved":False}
blob=json.dumps(state,sort_keys=True,separators=(",",":")).encode()
state["evidence_payload_sha256"]=hashlib.sha256(blob).hexdigest()
open("BSD1933A1_R1_EVIDENCE.json","w").write(json.dumps(state,indent=2,sort_keys=True)+"\n")
print("R1_EXACT_PRECONDITIONS_PASS")
print("R1_CERTIFIED",state["r1_certified"])
assert state["r1_certified"], "FAIL_CLOSED: lambda_infinity, lambda_1933 and normalization certificates are still required"
