#!/usr/bin/env python3
"""C8 proof-artifact gate. A proof is accepted only with a successful deterministic verifier result."""
from __future__ import annotations
import hashlib,re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def certify_prime(proof_input:dict,proof_artifact:bytes,verification:dict)->dict:
 if proof_input.get('schema')!='pi-prefix-proof-input-v1' or proof_input.get('status')!='GREEN' or proof_input.get('classification')!='PROOF_INPUT_ONLY':raise ValueError('C7 GREEN proof input required')
 if not proof_artifact:raise ValueError('empty proof artifact')
 proof_sha=hashlib.sha256(proof_artifact).hexdigest()
 if verification.get('proof_sha256')!=proof_sha:raise ValueError('verifier/proof digest mismatch')
 if verification.get('candidate_sha256')!=proof_input.get('candidate_sha256'):raise ValueError('verifier/candidate mismatch')
 if verification.get('method')!=proof_input.get('proof_method'):raise ValueError('proof method mismatch')
 if not verification.get('verifier_name') or not verification.get('verifier_version'):raise ValueError('verifier provenance required')
 if verification.get('deterministic') is not True:raise ValueError('deterministic verifier required')
 if verification.get('exit_code') != 0 or verification.get('result')!='PRIME_PROVED':raise ValueError('successful PRIME_PROVED verification required')
 return {'schema':'pi-prefix-prime-proof-v1','status':'GREEN','candidate_position':proof_input['candidate_position'],'candidate_sha256':proof_input['candidate_sha256'],'proof_sha256':proof_sha,'proof_method':proof_input['proof_method'],'verifier_name':verification['verifier_name'],'verifier_version':verification['verifier_version'],'classification':'PRIME_PROOF_VERIFIED','is_primality_proof':True,'next_stage':'C9_PROOF_VERIFIER'}
