#!/usr/bin/env python3
"""C9 independent proof-verifier gate."""
from __future__ import annotations
import re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def certify_independent_verification(c8:dict,verification:dict)->dict:
 if c8.get('schema')!='pi-prefix-prime-proof-v1' or c8.get('status')!='GREEN' or c8.get('classification')!='PRIME_PROOF_VERIFIED' or c8.get('is_primality_proof') is not True:raise ValueError('C8 verified proof required')
 for k in ('candidate_sha256','proof_sha256'):
  if not HEX64.fullmatch(c8.get(k,'') or ''):raise ValueError('invalid C8 digest')
 if verification.get('candidate_sha256')!=c8['candidate_sha256'] or verification.get('proof_sha256')!=c8['proof_sha256']:raise ValueError('independent verifier binding mismatch')
 if verification.get('result')!='PRIME_PROVED' or verification.get('exit_code')!=0 or verification.get('deterministic') is not True:raise ValueError('independent verification failed')
 name=verification.get('verifier_name');version=verification.get('verifier_version')
 if not name or not version:raise ValueError('independent verifier provenance required')
 if name==c8.get('verifier_name') and version==c8.get('verifier_version'):raise ValueError('C9 verifier must be independently identified from C8 verifier')
 return {'schema':'pi-prefix-independent-proof-verification-v1','status':'GREEN','candidate_position':c8['candidate_position'],'candidate_sha256':c8['candidate_sha256'],'proof_sha256':c8['proof_sha256'],'primary_verifier':{'name':c8['verifier_name'],'version':c8['verifier_version']},'independent_verifier':{'name':name,'version':version},'classification':'INDEPENDENT_PRIME_PROOF_VERIFIED','is_primality_proof':True,'next_stage':'C10_INDEPENDENT_REPRODUCTION'}
