#!/usr/bin/env python3
"""C14 master gate: aggregate stage evidence without upgrading its epistemic class."""
from __future__ import annotations
import hashlib,json,re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def _digest(x):return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def certify_master(stages:list[dict],profile:str)->dict:
 if profile not in ('MECHANICAL','FACTUAL'):raise ValueError('profile must be MECHANICAL or FACTUAL')
 expected=[f'C{i}' for i in range(15)]
 by={s.get('stage'):s for s in stages}
 if set(by)!=set(expected) or len(stages)!=15:raise ValueError('exactly one C0-C14 stage record required')
 ordered=[]
 for name in expected:
  s=by[name];status=s.get('status');cls=s.get('classification');sha=s.get('evidence_sha256')
  if name=='C11':
   if status not in ('GREEN','SKIPPED_OPTIONAL'):raise ValueError('C11 invalid')
  elif status!='GREEN':raise ValueError(f'{name} not GREEN')
  if not HEX64.fullmatch(sha or ''):raise ValueError(f'{name} evidence digest invalid')
  if profile=='FACTUAL' and name!='C11' and cls in ('MECHANICAL_GREEN','SYNTHETIC','SCHEMA_ONLY'):raise ValueError(f'{name} is not factual evidence')
  ordered.append({'stage':name,'status':status,'classification':cls,'evidence_sha256':sha})
 classification='FACTUAL_CHAIN_VERIFIED' if profile=='FACTUAL' else 'MECHANICAL_CHAIN_VERIFIED'
 return {'schema':'pi-prefix-master-certificate-v1','status':'GREEN','profile':profile,'classification':classification,'chain_sha256':_digest(ordered),'stages':ordered,'is_factual_pi314t_result':profile=='FACTUAL'}
