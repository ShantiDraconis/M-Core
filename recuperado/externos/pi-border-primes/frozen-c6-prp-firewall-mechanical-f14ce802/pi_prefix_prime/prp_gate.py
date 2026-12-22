#!/usr/bin/env python3
"""C6 PRP evidence gate. PRP is screening evidence, never a primality proof."""
from __future__ import annotations
import hashlib,json,re
HEX64=re.compile(r'^[0-9a-f]{64}$')

def validate_prp(candidate,sieve_cert,prp):
 if type(candidate) is not int or candidate<1:raise ValueError('invalid candidate position')
 if sieve_cert.get('schema')!='pi-prefix-sieve-v2' or sieve_cert.get('status')!='GREEN':raise ValueError('C5 GREEN required')
 if candidate not in sieve_cert.get('candidate_positions',[]):raise ValueError('position did not survive C5')
 if prp.get('classification')!='PROBABLE_PRIME_ONLY':raise ValueError('PRP classification must be explicit')
 alg=prp.get('algorithm');version=prp.get('implementation_version');digest=prp.get('candidate_sha256')
 if not alg or not version or not HEX64.fullmatch(digest or ''):raise ValueError('incomplete PRP provenance')
 result=prp.get('result')
 if result not in ('PROBABLE_PRIME','COMPOSITE'):raise ValueError('invalid PRP result')
 return {'schema':'pi-prefix-prp-certificate-v1','status':'GREEN','candidate_position':candidate,'candidate_sha256':digest,'algorithm':alg,'implementation_version':version,'result':result,'classification':'PROBABLE_PRIME_ONLY' if result=='PROBABLE_PRIME' else 'COMPOSITE_WITNESS','is_primality_proof':False,'next_stage':'C7_PROOF_INPUT' if result=='PROBABLE_PRIME' else None}
