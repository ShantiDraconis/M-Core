#!/usr/bin/env python3
"""C8 v2 proof-artifact verification gate; mechanical validation of deterministic proof evidence."""
from __future__ import annotations
import hashlib,re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def certify_prime(proof_input:dict,proof_artifact:bytes,verification:dict)->dict:
 if proof_input.get('schema')!='pi-prefix-proof-input-v2' or proof_input.get('status')!='GREEN' or proof_input.get('classification')!='PROOF_INPUT_ONLY':raise ValueError('C7 v2 GREEN required')
 if proof_input.get('is_primality_proof') is not False:raise ValueError('invalid C7 epistemic state')
 if not proof_artifact:raise ValueError('empty proof artifact')
 proof_sha=hashlib.sha256(proof_artifact).hexdigest()
 required=('verifier_name','verifier_version','command','environment_sha256','verifier_executable_sha256','stdout_sha256','stderr_sha256')
 if any(not verification.get(k) for k in required):raise ValueError('complete verifier provenance required')
 for k in ('environment_sha256','verifier_executable_sha256','stdout_sha256','stderr_sha256'):
  if not HEX64.fullmatch(verification[k]):raise ValueError('invalid verifier provenance digest')
 if verification.get('proof_sha256')!=proof_sha or verification.get('candidate_sha256')!=proof_input.get('candidate_sha256'):raise ValueError('proof/candidate binding mismatch')
 if verification.get('method')!=proof_input.get('proof_method'):raise ValueError('proof method mismatch')
 if verification.get('deterministic') is not True or type(verification.get('exit_code')) is not int or verification['exit_code']!=0 or verification.get('result')!='PRIME_PROVED':raise ValueError('deterministic PRIME_PROVED verification required')
 return {'schema':'pi-prefix-prime-proof-v2','status':'GREEN','candidate_position':proof_input['candidate_position'],'candidate_sha256':proof_input['candidate_sha256'],'c4_prefix_sha256':proof_input['c4_prefix_sha256'],'manifest_digest':proof_input['manifest_digest'],'c5_survivor_event_sha256':proof_input['c5_survivor_event_sha256'],'proof_sha256':proof_sha,'proof_method':proof_input['proof_method'],'proof_tool_sha256':proof_input['proof_tool_sha256'],'verifier_name':verification['verifier_name'],'verifier_version':verification['verifier_version'],'verifier_executable_sha256':verification['verifier_executable_sha256'],'environment_sha256':verification['environment_sha256'],'command':verification['command'],'stdout_sha256':verification['stdout_sha256'],'stderr_sha256':verification['stderr_sha256'],'exit_code':0,'classification':'PRIME_PROOF_VERIFIED','is_primality_proof':True,'next_stage':'C9_INDEPENDENT_VERIFIER_V2'}
