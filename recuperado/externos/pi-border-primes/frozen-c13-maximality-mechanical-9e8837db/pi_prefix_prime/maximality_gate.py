#!/usr/bin/env python3
"""C13 maximality/coverage gate for largest certified prime Pi-prefix position."""
from __future__ import annotations
import hashlib,json,re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def _digest(x):return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def certify_maximality(c12:dict,upper_bound:int,coverage:list[dict])->dict:
 if c12.get('schema')!='pi-prefix-record-comparison-v1' or c12.get('status')!='GREEN':raise ValueError('C12 GREEN required')
 n=c12.get('candidate_position')
 if type(n) is not int or n<1 or type(upper_bound) is not int or upper_bound<n:raise ValueError('invalid maximality interval')
 expected=n+1
 normalized=[]
 for row in coverage:
  p=row.get('position')
  if type(p) is not int or p!=expected:raise ValueError('coverage must be unique, ordered, and contiguous')
  cls=row.get('classification');w=row.get('witness_sha256')
  if cls not in ('COMPOSITE_SIEVE_WITNESS','COMPOSITE_PROOF') or not HEX64.fullmatch(w or ''):raise ValueError('certified compositeness witness required')
  normalized.append({'position':p,'classification':cls,'witness_sha256':w});expected+=1
 if expected!=upper_bound+1:raise ValueError('coverage does not reach upper bound')
 return {'schema':'pi-prefix-maximality-coverage-v1','status':'GREEN','candidate_position':n,'candidate_sha256':c12['candidate_sha256'],'upper_bound':upper_bound,'covered_positions':len(normalized),'coverage_sha256':_digest(normalized),'classification':'MAXIMALITY_WITHIN_DECLARED_BOUND_VERIFIED','is_global_record_proof':False,'next_stage':'C14_MASTER'}
