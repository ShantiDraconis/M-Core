#!/usr/bin/env python3
"""C10 independent reproduction gate."""
from __future__ import annotations
import re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def certify_reproduction(c9:dict,reproduction:dict)->dict:
 if c9.get('schema')!='pi-prefix-independent-proof-verification-v1' or c9.get('status')!='GREEN' or c9.get('classification')!='INDEPENDENT_PRIME_PROOF_VERIFIED':raise ValueError('C9 GREEN required')
 required=('candidate_sha256','proof_sha256')
 if any(not HEX64.fullmatch(c9.get(k,'') or '') for k in required):raise ValueError('invalid C9 digest')
 if reproduction.get('candidate_sha256')!=c9['candidate_sha256'] or reproduction.get('proof_sha256')!=c9['proof_sha256']:raise ValueError('reproduction digest mismatch')
 if reproduction.get('candidate_position')!=c9['candidate_position']:raise ValueError('reproduction position mismatch')
 if reproduction.get('result')!='PRIME_PROVED' or reproduction.get('exit_code')!=0:raise ValueError('reproduction did not prove prime')
 if reproduction.get('fresh_environment') is not True:raise ValueError('fresh environment required')
 env=reproduction.get('environment_id');tool=reproduction.get('toolchain');version=reproduction.get('toolchain_version')
 if not env or not tool or not version:raise ValueError('reproduction provenance required')
 independent=c9.get('independent_verifier',{})
 if tool==independent.get('name') and version==independent.get('version'):raise ValueError('reproduction toolchain must be independently identified')
 return {'schema':'pi-prefix-independent-reproduction-v1','status':'GREEN','candidate_position':c9['candidate_position'],'candidate_sha256':c9['candidate_sha256'],'proof_sha256':c9['proof_sha256'],'environment_id':env,'toolchain':tool,'toolchain_version':version,'classification':'INDEPENDENT_REPRODUCTION_VERIFIED','is_primality_proof':True,'next_stage':'C11_FORMAL_THEOREM_OPTIONAL'}
