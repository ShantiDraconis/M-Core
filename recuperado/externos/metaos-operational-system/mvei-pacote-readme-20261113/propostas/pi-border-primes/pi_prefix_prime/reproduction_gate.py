#!/usr/bin/env python3
"""G9/C10 v2: fresh independent reproduction bound to C9 v2."""
from __future__ import annotations
import re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def _h(x): return isinstance(x,str) and HEX64.fullmatch(x) is not None
def certify_reproduction(c9:dict,reproduction:dict)->dict:
 if c9.get('schema')!='pi-prefix-independent-proof-verification-v2' or c9.get('status')!='GREEN' or c9.get('classification')!='INDEPENDENT_PRIME_PROOF_VERIFIED' or c9.get('is_primality_proof') is not True: raise ValueError('C9 v2 GREEN required')
 for k in ('candidate_sha256','proof_sha256','prefix_sha256','manifest_digest','c5_survivor_event_sha256'):
  if not _h(c9.get(k)): raise ValueError('invalid C9 binding digest')
 required=('candidate_sha256','proof_sha256','candidate_position','result','exit_code','fresh_environment','environment_sha256','toolchain','toolchain_version','toolchain_executable_sha256','command','stdout_sha256','stderr_sha256')
 if any(k not in reproduction for k in required): raise ValueError('complete reproduction provenance required')
 for k in ('environment_sha256','toolchain_executable_sha256','stdout_sha256','stderr_sha256'):
  if not _h(reproduction.get(k)): raise ValueError('invalid reproduction provenance digest')
 if reproduction['candidate_sha256']!=c9['candidate_sha256'] or reproduction['proof_sha256']!=c9['proof_sha256'] or reproduction['candidate_position']!=c9['candidate_position']: raise ValueError('reproduction binding mismatch')
 if reproduction['result']!='PRIME_PROVED' or type(reproduction['exit_code']) is not int or reproduction['exit_code']!=0 or reproduction['fresh_environment'] is not True: raise ValueError('reproduction did not independently prove prime')
 used_exec={c9['primary_verifier']['executable_sha256'],c9['independent_verifier']['executable_sha256']};used_env={c9['primary_verifier']['environment_sha256'],c9['independent_verifier']['environment_sha256']}
 if reproduction['toolchain_executable_sha256'] in used_exec: raise ValueError('reproduction executable must be third independently hashed toolchain')
 if reproduction['environment_sha256'] in used_env: raise ValueError('reproduction environment must be fresh and independently hashed')
 return {'schema':'pi-prefix-independent-reproduction-v2','status':'GREEN','candidate_position':c9['candidate_position'],'candidate_sha256':c9['candidate_sha256'],'proof_sha256':c9['proof_sha256'],'prefix_sha256':c9['prefix_sha256'],'manifest_digest':c9['manifest_digest'],'c5_survivor_event_sha256':c9['c5_survivor_event_sha256'],'environment_sha256':reproduction['environment_sha256'],'toolchain':reproduction['toolchain'],'toolchain_version':reproduction['toolchain_version'],'toolchain_executable_sha256':reproduction['toolchain_executable_sha256'],'command':reproduction['command'],'stdout_sha256':reproduction['stdout_sha256'],'stderr_sha256':reproduction['stderr_sha256'],'classification':'INDEPENDENT_REPRODUCTION_VERIFIED','is_primality_proof':True,'next_stage':'G10_MAXIMALITY_COVERAGE'}
