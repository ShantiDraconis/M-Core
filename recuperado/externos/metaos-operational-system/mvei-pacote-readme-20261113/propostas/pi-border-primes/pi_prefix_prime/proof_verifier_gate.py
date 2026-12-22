#!/usr/bin/env python3
"""G9/C9 v2: independent deterministic verification of a C8 v2 prime proof."""
from __future__ import annotations
import re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def _h(x): return isinstance(x,str) and HEX64.fullmatch(x) is not None
def certify_independent_verification(c8:dict,verification:dict)->dict:
 if c8.get('schema')!='pi-prefix-prime-proof-v2' or c8.get('status')!='GREEN' or c8.get('classification')!='PRIME_PROOF_VERIFIED' or c8.get('is_primality_proof') is not True: raise ValueError('C8 v2 verified proof required')
 for k in ('candidate_sha256','proof_sha256','prefix_sha256','manifest_digest','c5_survivor_event_sha256','verifier_executable_sha256','environment_sha256'):
  if not _h(c8.get(k)): raise ValueError('invalid C8 binding/provenance digest')
 required=('candidate_sha256','proof_sha256','verifier_name','verifier_version','verifier_executable_sha256','environment_sha256','command','stdout_sha256','stderr_sha256')
 if any(not verification.get(k) for k in required): raise ValueError('complete independent verifier provenance required')
 for k in ('verifier_executable_sha256','environment_sha256','stdout_sha256','stderr_sha256'):
  if not _h(verification[k]): raise ValueError('invalid independent verifier digest')
 if verification['candidate_sha256']!=c8['candidate_sha256'] or verification['proof_sha256']!=c8['proof_sha256']: raise ValueError('independent verifier binding mismatch')
 if verification.get('candidate_position')!=c8.get('candidate_position'): raise ValueError('candidate position mismatch')
 if verification.get('result')!='PRIME_PROVED' or type(verification.get('exit_code')) is not int or verification['exit_code']!=0 or verification.get('deterministic') is not True: raise ValueError('independent verification failed')
 if verification['verifier_executable_sha256']==c8['verifier_executable_sha256']: raise ValueError('independent verifier executable must differ from C8')
 if verification['environment_sha256']==c8['environment_sha256']: raise ValueError('independent verifier environment must differ from C8')
 return {'schema':'pi-prefix-independent-proof-verification-v2','status':'GREEN','candidate_position':c8['candidate_position'],'candidate_sha256':c8['candidate_sha256'],'proof_sha256':c8['proof_sha256'],'prefix_sha256':c8['prefix_sha256'],'manifest_digest':c8['manifest_digest'],'c5_survivor_event_sha256':c8['c5_survivor_event_sha256'],'primary_verifier':{'name':c8['verifier_name'],'version':c8['verifier_version'],'executable_sha256':c8['verifier_executable_sha256'],'environment_sha256':c8['environment_sha256']},'independent_verifier':{'name':verification['verifier_name'],'version':verification['verifier_version'],'executable_sha256':verification['verifier_executable_sha256'],'environment_sha256':verification['environment_sha256'],'command':verification['command'],'stdout_sha256':verification['stdout_sha256'],'stderr_sha256':verification['stderr_sha256']},'classification':'INDEPENDENT_PRIME_PROOF_VERIFIED','is_primality_proof':True,'next_stage':'G9_REPRODUCTION_V2'}
