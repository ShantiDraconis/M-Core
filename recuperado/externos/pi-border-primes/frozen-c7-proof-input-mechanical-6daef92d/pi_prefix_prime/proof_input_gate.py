#!/usr/bin/env python3
"""C7 deterministic primality-proof input gate; this stage prepares proof input, it does not prove primality."""
from __future__ import annotations
import hashlib,re
HEX64=re.compile(r'^[0-9a-f]{64}$')

def integer_sha256(decimal_integer:str)->str:return hashlib.sha256(decimal_integer.encode('ascii')).hexdigest()
def build_proof_input(candidate_position:int,decimal_integer:str,prp_cert:dict,method:str,tool_version:str)->dict:
 if type(candidate_position) is not int or candidate_position<1:raise ValueError('invalid candidate position')
 if not decimal_integer or not decimal_integer.isascii() or not decimal_integer.isdigit() or decimal_integer[0]=='0':raise ValueError('candidate must be canonical positive decimal integer')
 if len(decimal_integer)!=candidate_position+1 or decimal_integer[0]!='3':raise ValueError('candidate length/prefix convention mismatch')
 if prp_cert.get('schema')!='pi-prefix-prp-certificate-v1' or prp_cert.get('status')!='GREEN':raise ValueError('C6 GREEN required')
 if prp_cert.get('classification')!='PROBABLE_PRIME_ONLY' or prp_cert.get('result')!='PROBABLE_PRIME' or prp_cert.get('is_primality_proof') is not False:raise ValueError('C6 probable-prime evidence required')
 if prp_cert.get('candidate_position')!=candidate_position:raise ValueError('candidate position mismatch')
 digest=integer_sha256(decimal_integer)
 if prp_cert.get('candidate_sha256')!=digest:raise ValueError('candidate digest mismatch')
 if not method or not tool_version:raise ValueError('proof method/tool version required')
 return {'schema':'pi-prefix-proof-input-v1','status':'GREEN','candidate_position':candidate_position,'candidate_sha256':digest,'decimal_digits':len(decimal_integer),'proof_method':method,'proof_tool_version':tool_version,'classification':'PROOF_INPUT_ONLY','is_primality_proof':False,'next_stage':'C8_PRIME_PROOF'}
