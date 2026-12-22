#!/usr/bin/env python3
"""C6 v2 PRP firewall bound to C5 v3 streaming survivor evidence."""
from __future__ import annotations
import re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def validate_prp(candidate:int,sieve_cert:dict,survivor:dict,prp:dict)->dict:
 if type(candidate) is not int or candidate<1:raise ValueError('invalid candidate position')
 if sieve_cert.get('schema')!='pi-prefix-sieve-v3' or sieve_cert.get('status')!='GREEN':raise ValueError('C5 v3 GREEN required')
 for k in ('sieve_id','chunk_sha256','candidate_positions_sha256'):
  if not HEX64.fullmatch(sieve_cert.get(k,'') or ''):raise ValueError('invalid C5 provenance')
 if not (sieve_cert.get('chunk_start')<=candidate<=sieve_cert.get('chunk_end')):raise ValueError('candidate outside C5 work unit')
 if survivor.get('position')!=candidate or survivor.get('classification')!='C5_SURVIVOR':raise ValueError('C5 survivor evidence required')
 if survivor.get('sieve_id')!=sieve_cert['sieve_id'] or survivor.get('chunk_sha256')!=sieve_cert['chunk_sha256']:raise ValueError('survivor/C5 binding mismatch')
 if not HEX64.fullmatch(survivor.get('event_sha256','') or ''):raise ValueError('survivor event digest required')
 if prp.get('classification')!='PROBABLE_PRIME_ONLY':raise ValueError('PRP classification must be explicit')
 alg=prp.get('algorithm');version=prp.get('implementation_version');exe=prp.get('executable_sha256');digest=prp.get('candidate_sha256')
 if not alg or not version or not HEX64.fullmatch(exe or '') or not HEX64.fullmatch(digest or ''):raise ValueError('incomplete PRP provenance')
 result=prp.get('result')
 if result not in ('PROBABLE_PRIME','COMPOSITE'):raise ValueError('invalid PRP result')
 return {'schema':'pi-prefix-prp-certificate-v2','status':'GREEN','candidate_position':candidate,'candidate_sha256':digest,'c5_survivor_event_sha256':survivor['event_sha256'],'sieve_id':sieve_cert['sieve_id'],'chunk_sha256':sieve_cert['chunk_sha256'],'algorithm':alg,'implementation_version':version,'executable_sha256':exe,'result':result,'classification':'PROBABLE_PRIME_ONLY' if result=='PROBABLE_PRIME' else 'COMPOSITE_WITNESS','is_primality_proof':False,'next_stage':'C7_PROOF_INPUT_V2' if result=='PROBABLE_PRIME' else None}
