#!/usr/bin/env python3
import json,sys
p=sys.argv[1] if len(sys.argv)>1 else "BSD1933A1_R2_CERTIFICATE.json"
d=json.load(open(p))
assert d["schema"]=="BSD_1933A1_R2_CERTIFICATE_V1"
assert d["proof_all"] is True
assert d["rank"]==2 and d["torsion_order"]==1
assert d["saturation_certified"] is True
assert isinstance(d["basis_index"],int) and d["basis_index"]>=1
assert d["bsd_proved"] is False
print("R2_CERTIFICATE_VALID")
print("BASIS_INDEX",d["basis_index"])
