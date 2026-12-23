#!/usr/bin/env python3
"""C11 v2 optional formal-theorem attachment bound to corrected C10 v2."""
from __future__ import annotations
import re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def _h(x):return isinstance(x,str) and HEX64.fullmatch(x) is not None
def formal_theorem_status(c10:dict,formal:dict|None)->dict:
 if c10.get('schema')!='pi-prefix-independent-reproduction-v2' or c10.get('status')!='GREEN' or c10.get('classification')!='INDEPENDENT_REPRODUCTION_VERIFIED' or c10.get('is_primality_proof') is not True:raise ValueError('C10 v2 GREEN required')
 for k in ('candidate_sha256','proof_sha256','prefix_sha256','manifest_digest','c5_survivor_event_sha256'):
  if not _h(c10.get(k)):raise ValueError('invalid C10 binding digest')
 base={'schema':'pi-prefix-formal-theorem-v2','candidate_position':c10['candidate_position'],'candidate_sha256':c10['candidate_sha256'],'proof_sha256':c10['proof_sha256'],'prefix_sha256':c10['prefix_sha256'],'manifest_digest':c10['manifest_digest'],'c5_survivor_event_sha256':c10['c5_survivor_event_sha256'],'next_stage':'C12_RECORD_COMPARISON_V2','is_required_for_primality':False}
 if formal is None:return {**base,'status':'SKIPPED_OPTIONAL','classification':'OPTIONAL_NOT_PROVIDED'}
 for k in ('source_sha256','environment_sha256'):
  if not _h(formal.get(k)):raise ValueError('formal provenance digest required')
 if formal.get('candidate_sha256')!=c10['candidate_sha256']:raise ValueError('formal candidate mismatch')
 if formal.get('kernel') not in ('Lean','Coq','Isabelle','HOL Light'):raise ValueError('unsupported/unspecified proof kernel')
 if not formal.get('kernel_version') or not formal.get('theorem_name'):raise ValueError('formal theorem provenance required')
 if formal.get('axiom_free') is not True or formal.get('placeholder_free') is not True or formal.get('compiled') is not True:raise ValueError('formal theorem must compile without axioms/placeholders')
 return {**base,'status':'GREEN','classification':'OPTIONAL_FORMAL_THEOREM_VERIFIED','kernel':formal['kernel'],'kernel_version':formal['kernel_version'],'theorem_name':formal['theorem_name'],'source_sha256':formal['source_sha256'],'environment_sha256':formal['environment_sha256']}
