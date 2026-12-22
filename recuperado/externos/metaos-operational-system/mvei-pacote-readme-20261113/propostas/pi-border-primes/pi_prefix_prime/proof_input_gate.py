#!/usr/bin/env python3
"""C7 v2 deterministic proof-input gate with exact corrected-chain bindings."""
from __future__ import annotations
import hashlib,re
HEX64=re.compile(r'^[0-9a-f]{64}$');METHODS={'ECPP','APR-CL'}
def integer_sha256(s:str)->str:return hashlib.sha256(s.encode('ascii')).hexdigest()
def build_proof_input(candidate_position:int,decimal_integer:str,prp_cert:dict,c4_prefix_sha256:str,manifest_digest:str,method:str,tool_version:str,tool_sha256:str)->dict:
 if type(candidate_position) is not int or candidate_position<1:raise ValueError('invalid candidate position')
 if not decimal_integer or not decimal_integer.isascii() or not decimal_integer.isdigit() or decimal_integer[0]!='3' or len(decimal_integer)!=candidate_position+1:raise ValueError('candidate convention mismatch')
 if prp_cert.get('schema')!='pi-prefix-prp-certificate-v2' or prp_cert.get('status')!='GREEN':raise ValueError('C6 v2 GREEN required')
 if prp_cert.get('classification')!='PROBABLE_PRIME_ONLY' or prp_cert.get('result')!='PROBABLE_PRIME' or prp_cert.get('is_primality_proof') is not False:raise ValueError('probable-prime evidence required')
 digest=integer_sha256(decimal_integer)
 if prp_cert.get('candidate_position')!=candidate_position or prp_cert.get('candidate_sha256')!=digest:raise ValueError('candidate binding mismatch')
 if not HEX64.fullmatch(c4_prefix_sha256 or '') or not HEX64.fullmatch(manifest_digest or '') or not HEX64.fullmatch(tool_sha256 or ''):raise ValueError('exact provenance digests required')
 if method not in METHODS or not tool_version:raise ValueError('approved proof profile required')
 return {'schema':'pi-prefix-proof-input-v2','status':'GREEN','candidate_position':candidate_position,'candidate_sha256':digest,'decimal_digits':len(decimal_integer),'c4_prefix_sha256':c4_prefix_sha256,'manifest_digest':manifest_digest,'c5_survivor_event_sha256':prp_cert['c5_survivor_event_sha256'],'proof_method':method,'proof_tool_version':tool_version,'proof_tool_sha256':tool_sha256,'classification':'PROOF_INPUT_ONLY','is_primality_proof':False,'next_stage':'C8_PRIME_PROOF_V2'}
