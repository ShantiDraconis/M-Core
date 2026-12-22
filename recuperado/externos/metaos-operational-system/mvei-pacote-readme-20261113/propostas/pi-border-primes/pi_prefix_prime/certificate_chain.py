#!/usr/bin/env python3
"""Fail-closed C0-C13 certificate chain for a Pi-prefix prime claim."""
from __future__ import annotations
import hashlib,json
STAGES=[
('C0_SOURCE_MANIFEST_CERT',()),('C1_DECODE_CERT',('C0_SOURCE_MANIFEST_CERT',)),
('C2_OBJECT_CERTS',('C1_DECODE_CERT',)),('C3_GLOBAL_PI_CERT',('C2_OBJECT_CERTS',)),
('C4_PREFIX_IDENTITY_CERT',('C3_GLOBAL_PI_CERT',)),('C5_SIEVE_CERT',('C4_PREFIX_IDENTITY_CERT',)),
('C6_PRP_CERT',('C5_SIEVE_CERT',)),('C7_PROOF_INPUT_CERT',('C6_PRP_CERT',)),
('C8_PRIME_PROOF_CERT',('C7_PROOF_INPUT_CERT',)),('C9_PROOF_VERIFIER_CERT',('C8_PRIME_PROOF_CERT',)),
('C10_INDEPENDENT_REPRODUCTION_CERT',('C9_PROOF_VERIFIER_CERT',)),
('C11_FORMAL_THEOREM_CERT',('C10_INDEPENDENT_REPRODUCTION_CERT',)),
('C12_RECORD_CERT',('C11_FORMAL_THEOREM_CERT',)),('C13_MASTER_CERT',('C12_RECORD_CERT',))]

def certify(stage,evidence,prior):
 req=dict(STAGES)[stage]; deps=all(prior.get(x,{}).get('status')=='GREEN' and prior[x].get('frozen') is True for x in req)
 ev=bool(evidence.get('verified'))
 status='GREEN' if deps and ev else 'RED'
 core={'schema':'pi-prefix-certificate-v1','stage':stage,'requires':list(req),'dependencies_green':deps,'evidence':evidence,'status':status,'frozen':status=='GREEN'}
 core['certificate_sha256']=hashlib.sha256(json.dumps(core,sort_keys=True,separators=(',',':')).encode()).hexdigest();return core

def next_stage(prior):
 for s,_ in STAGES:
  if prior.get(s,{}).get('status')!='GREEN':return s
 return None
