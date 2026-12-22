#!/usr/bin/env python3
"""C11 optional formal-theorem attachment. Absence cannot block C12; presence must be auditable."""
from __future__ import annotations
import re
HEX64=re.compile(r'^[0-9a-f]{64}$')
def formal_theorem_status(c10:dict,formal:dict|None)->dict:
 if c10.get('schema')!='pi-prefix-independent-reproduction-v1' or c10.get('status')!='GREEN' or c10.get('classification')!='INDEPENDENT_REPRODUCTION_VERIFIED':raise ValueError('C10 GREEN required')
 base={'schema':'pi-prefix-formal-theorem-v1','candidate_position':c10['candidate_position'],'candidate_sha256':c10['candidate_sha256'],'proof_sha256':c10['proof_sha256'],'next_stage':'C12_RECORD_COMPARISON','is_required_for_primality':False}
 if formal is None:
  return {**base,'status':'SKIPPED_OPTIONAL','classification':'OPTIONAL_NOT_PROVIDED'}
 for k in ('source_sha256','environment_sha256'):
  if not HEX64.fullmatch(formal.get(k,'') or ''):raise ValueError('formal provenance digest required')
 if formal.get('candidate_sha256')!=c10['candidate_sha256']:raise ValueError('formal candidate mismatch')
 if formal.get('kernel') not in ('Lean','Coq','Isabelle','HOL Light'):raise ValueError('unsupported/unspecified proof kernel')
 if not formal.get('kernel_version') or not formal.get('theorem_name'):raise ValueError('formal theorem provenance required')
 if formal.get('axiom_free') is not True or formal.get('placeholder_free') is not True or formal.get('compiled') is not True:raise ValueError('formal theorem must compile without axioms/placeholders')
 return {**base,'status':'GREEN','classification':'OPTIONAL_FORMAL_THEOREM_VERIFIED','kernel':formal['kernel'],'kernel_version':formal['kernel_version'],'theorem_name':formal['theorem_name'],'source_sha256':formal['source_sha256'],'environment_sha256':formal['environment_sha256']}
