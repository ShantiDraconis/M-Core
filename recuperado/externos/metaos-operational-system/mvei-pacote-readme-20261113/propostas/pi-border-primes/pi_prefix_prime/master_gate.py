#!/usr/bin/env python3
"""G11 v2 final master: aggregate minimal independent macro-obligations without epistemic promotion."""
from __future__ import annotations
import hashlib,json,re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def _h(x):return isinstance(x,str) and HEX64.fullmatch(x) is not None
def _digest(x):return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()
REQUIRED=('DATA_PREFIX','PRIME_INDEPENDENCE','MAXIMALITY_COVERAGE')
def certify_master(obligations:list[dict],profile:str)->dict:
 if profile not in ('MECHANICAL','FACTUAL'):raise ValueError('profile must be MECHANICAL or FACTUAL')
 by={o.get('obligation'):o for o in obligations}
 if len(obligations)!=3 or set(by)!=set(REQUIRED):raise ValueError('exactly DATA_PREFIX, PRIME_INDEPENDENCE, MAXIMALITY_COVERAGE required')
 ordered=[];binding=None
 for name in REQUIRED:
  o=by[name]
  if o.get('status')!='GREEN':raise ValueError(f'{name} not GREEN')
  ev=o.get('evidence_sha256');cls=o.get('classification')
  if not _h(ev):raise ValueError(f'{name} evidence digest invalid')
  if profile=='FACTUAL' and cls in ('MECHANICAL_GREEN','SYNTHETIC','SCHEMA_ONLY','MECHANICAL_CHAIN_VERIFIED'):raise ValueError(f'{name} is not factual evidence')
  b={k:o.get(k) for k in ('candidate_position','candidate_sha256','prefix_sha256','manifest_digest') if k in o}
  for k,v in b.items():
   if k!='candidate_position' and not _h(v):raise ValueError(f'{name} invalid {k}')
   if k=='candidate_position' and (type(v) is not int or v<1):raise ValueError(f'{name} invalid candidate position')
  if name=='DATA_PREFIX':
   if not _h(o.get('prefix_sha256')) or not _h(o.get('manifest_digest')):raise ValueError('DATA_PREFIX bindings required')
  else:
   if not all(k in b for k in ('candidate_position','candidate_sha256','prefix_sha256','manifest_digest')):raise ValueError(f'{name} complete candidate binding required')
   if binding is None:binding=b
   elif b!=binding:raise ValueError('macro obligation binding mismatch')
  ordered.append({'obligation':name,'status':'GREEN','classification':cls,'evidence_sha256':ev,**b})
 data=by['DATA_PREFIX']
 if binding is None or data['prefix_sha256']!=binding['prefix_sha256'] or data['manifest_digest']!=binding['manifest_digest']:raise ValueError('data/proof chain binding mismatch')
 maxo=by['MAXIMALITY_COVERAGE'];upper=maxo.get('upper_bound');covered=maxo.get('covered_positions')
 if type(upper) is not int or upper<binding['candidate_position'] or type(covered) is not int or covered!=upper-binding['candidate_position']:raise ValueError('maximality cardinality mismatch')
 root=maxo.get('coverage_root_sha256')
 if not _h(root):raise ValueError('coverage root required')
 classification='FACTUAL_FINAL_CHAIN_VERIFIED' if profile=='FACTUAL' else 'MECHANICAL_FINAL_CHAIN_VERIFIED'
 return {'schema':'pi-prefix-final-master-v2','status':'GREEN','profile':profile,'classification':classification,'candidate_position':binding['candidate_position'],'candidate_sha256':binding['candidate_sha256'],'prefix_sha256':binding['prefix_sha256'],'manifest_digest':binding['manifest_digest'],'upper_bound':upper,'covered_positions':covered,'coverage_root_sha256':root,'obligations_sha256':_digest(ordered),'obligations':ordered,'is_factual_pi314t_result':profile=='FACTUAL','epistemic_note':'FACTUAL requires factual evidence for every required macro-obligation; MECHANICAL never implies the 314T result.'}
