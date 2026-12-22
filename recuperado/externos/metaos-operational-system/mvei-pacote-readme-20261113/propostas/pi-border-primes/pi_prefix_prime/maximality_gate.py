#!/usr/bin/env python3
"""C13 v2 maximality: compact contiguous interval commitments, not one JSON row per position."""
from __future__ import annotations
import hashlib,json,re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def _h(x):return isinstance(x,str) and HEX64.fullmatch(x) is not None
def _digest(x):return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def certify_maximality(c12:dict,upper_bound:int,intervals:list[dict])->dict:
 if c12.get('schema')!='pi-prefix-record-comparison-v2' or c12.get('status')!='GREEN':raise ValueError('C12 v2 GREEN required')
 for k in ('candidate_sha256','proof_sha256','prefix_sha256','manifest_digest','c5_survivor_event_sha256'):
  if not _h(c12.get(k)):raise ValueError('invalid C12 binding digest')
 n=c12.get('candidate_position')
 if type(n) is not int or n<1 or type(upper_bound) is not int or upper_bound<n:raise ValueError('invalid maximality interval')
 expected=n+1;normalized=[];total=0;counts={}
 allowed={'COMPOSITE_SIEVE_WITNESS','COMPOSITE_ARITHMETIC_WITNESS','COMPOSITE_PROOF'}
 for row in intervals:
  a=row.get('start');b=row.get('end');cls=row.get('classification');root=row.get('witness_root_sha256');count=row.get('count')
  if type(a) is not int or type(b) is not int or a!=expected or b<a:raise ValueError('coverage intervals must be ordered, unique, contiguous')
  if cls not in allowed or not _h(root):raise ValueError('certified compositeness interval commitment required')
  actual=b-a+1
  if type(count) is not int or count!=actual:raise ValueError('interval count mismatch')
  normalized.append({'start':a,'end':b,'count':actual,'classification':cls,'witness_root_sha256':root});total+=actual;counts[cls]=counts.get(cls,0)+actual;expected=b+1
 if expected!=upper_bound+1:raise ValueError('coverage does not reach upper bound')
 return {'schema':'pi-prefix-maximality-coverage-v2','status':'GREEN','candidate_position':n,'candidate_sha256':c12['candidate_sha256'],'proof_sha256':c12['proof_sha256'],'prefix_sha256':c12['prefix_sha256'],'manifest_digest':c12['manifest_digest'],'c5_survivor_event_sha256':c12['c5_survivor_event_sha256'],'upper_bound':upper_bound,'covered_positions':total,'interval_count':len(normalized),'witness_class_counts':counts,'coverage_root_sha256':_digest(normalized),'classification':'MAXIMALITY_WITHIN_DECLARED_BOUND_VERIFIED','is_global_record_proof':False,'next_stage':'C14_MASTER_V2'}
