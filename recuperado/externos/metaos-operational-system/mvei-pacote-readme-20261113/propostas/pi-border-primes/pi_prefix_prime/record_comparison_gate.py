#!/usr/bin/env python3
"""C12 v2 record comparison bound to corrected independent reproduction chain."""
from __future__ import annotations
import re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def _h(x):return isinstance(x,str) and HEX64.fullmatch(x) is not None
def compare_record(c10:dict,c11:dict,comparison:dict)->dict:
 if c10.get('schema')!='pi-prefix-independent-reproduction-v2' or c10.get('status')!='GREEN' or c10.get('classification')!='INDEPENDENT_REPRODUCTION_VERIFIED':raise ValueError('C10 v2 GREEN required')
 if c11.get('schema')!='pi-prefix-formal-theorem-v2' or c11.get('status') not in ('GREEN','SKIPPED_OPTIONAL'):raise ValueError('valid C11 v2 status required')
 for k in ('candidate_sha256','proof_sha256','prefix_sha256','manifest_digest','c5_survivor_event_sha256'):
  if not _h(c10.get(k)) or c11.get(k)!=c10.get(k):raise ValueError('C11/C10 binding mismatch')
 if c11.get('candidate_position')!=c10.get('candidate_position'):raise ValueError('C11/C10 position mismatch')
 corpus=comparison.get('corpus_sha256');snapshot=comparison.get('snapshot_sha256')
 if not _h(corpus) or not _h(snapshot):raise ValueError('comparison corpus/snapshot digest required')
 if not comparison.get('source_name') or not comparison.get('snapshot_date'):raise ValueError('comparison source/date required')
 position=c10['candidate_position'];prior=comparison.get('largest_certified_position')
 if prior is not None and (type(prior) is not int or prior<1):raise ValueError('invalid prior record position')
 relation='NO_PRIOR_CERTIFIED_RECORD' if prior is None else ('EXCEEDS_DECLARED_RECORD' if position>prior else ('EQUALS_DECLARED_RECORD' if position==prior else 'BELOW_DECLARED_RECORD'))
 return {'schema':'pi-prefix-record-comparison-v2','status':'GREEN','candidate_position':position,'candidate_sha256':c10['candidate_sha256'],'proof_sha256':c10['proof_sha256'],'prefix_sha256':c10['prefix_sha256'],'manifest_digest':c10['manifest_digest'],'c5_survivor_event_sha256':c10['c5_survivor_event_sha256'],'comparison_source':comparison['source_name'],'snapshot_date':comparison['snapshot_date'],'corpus_sha256':corpus,'snapshot_sha256':snapshot,'declared_prior_position':prior,'relation':relation,'classification':'RECORD_COMPARISON_ONLY','is_global_record_proof':False,'next_stage':'C13_MAXIMALITY_COVERAGE_V2'}
