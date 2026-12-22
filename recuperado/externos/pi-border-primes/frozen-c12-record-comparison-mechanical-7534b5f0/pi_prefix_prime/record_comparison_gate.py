#!/usr/bin/env python3
"""C12 record-comparison gate. Compares a certified candidate against a declared comparison corpus."""
from __future__ import annotations
import re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def compare_record(c10:dict,c11:dict,comparison:dict)->dict:
 if c10.get('schema')!='pi-prefix-independent-reproduction-v1' or c10.get('status')!='GREEN':raise ValueError('C10 GREEN required')
 if c11.get('schema')!='pi-prefix-formal-theorem-v1' or c11.get('status') not in ('GREEN','SKIPPED_OPTIONAL'):raise ValueError('valid C11 status required')
 if c11.get('candidate_sha256')!=c10.get('candidate_sha256') or c11.get('candidate_position')!=c10.get('candidate_position'):raise ValueError('C11/C10 binding mismatch')
 corpus=comparison.get('corpus_sha256');snapshot=comparison.get('snapshot_sha256')
 if not HEX64.fullmatch(corpus or '') or not HEX64.fullmatch(snapshot or ''):raise ValueError('comparison corpus/snapshot digest required')
 if not comparison.get('source_name') or not comparison.get('snapshot_date'):raise ValueError('comparison source/date required')
 position=c10['candidate_position'];prior=comparison.get('largest_certified_position')
 if prior is not None and (type(prior) is not int or prior<1):raise ValueError('invalid prior record position')
 relation='NO_PRIOR_CERTIFIED_RECORD' if prior is None else ('EXCEEDS_DECLARED_RECORD' if position>prior else ('EQUALS_DECLARED_RECORD' if position==prior else 'BELOW_DECLARED_RECORD'))
 return {'schema':'pi-prefix-record-comparison-v1','status':'GREEN','candidate_position':position,'candidate_sha256':c10['candidate_sha256'],'comparison_source':comparison['source_name'],'snapshot_date':comparison['snapshot_date'],'corpus_sha256':corpus,'snapshot_sha256':snapshot,'declared_prior_position':prior,'relation':relation,'classification':'RECORD_COMPARISON_ONLY','is_global_record_proof':False,'next_stage':'C13_MAXIMALITY_COVERAGE'}
