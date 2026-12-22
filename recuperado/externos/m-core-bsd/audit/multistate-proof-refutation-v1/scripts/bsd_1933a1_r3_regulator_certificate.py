#!/usr/bin/env python3
import json,decimal,sys
from decimal import Decimal as D
decimal.getcontext().prec=100
r1=json.load(open("BSD1933A1_R1_CERTIFICATE.json"))
r2=json.load(open("BSD1933A1_R2_CERTIFICATE.json"))
assert r1["r1_certified"] and r2["saturation_certified"]
def I(x): return (D(x["lower"]),D(x["upper"]))
def add(a,b): return(a[0]+b[0],a[1]+b[1])
def sub(a,b): return(a[0]-b[1],a[1]-b[0])
def mul(a,b):
 z=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]; return(min(z),max(z))
def scale(a,c): return (a[0]*c,a[1]*c) if c>=0 else (a[1]*c,a[0]*c)
P,Q,S=map(lambda k:I(r1["heights"][k]),["P","Q","PplusQ"])
pair=scale(sub(sub(S,P),Q),D("0.5"))
reg=sub(mul(P,Q),mul(pair,pair)); m=D(r2["basis_index"]); reg=scale(reg,D(1)/(m*m))
assert reg[0]>0
out={"schema":"BSD_1933A1_R3_REGULATOR_INTERVAL_V1","basis_index":int(m),
     "pairing_interval":list(map(str,pair)),"regulator_interval":list(map(str,reg)),
     "r3_certified":True,"bsd_proved":False}
open("BSD1933A1_R3_CERTIFICATE.json","w").write(json.dumps(out,indent=2,sort_keys=True)+"\n")
print("R3_CERTIFIED",out["regulator_interval"])
