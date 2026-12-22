#!/usr/bin/env python3
"""Generate the canonical audit skeleton for M001..M417.

Catalogue scope is not individual verification. Deep tags only mean that a source
analysis was located; they do not certify its empirical or historical correctness.
"""
from __future__ import annotations
import csv,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
SPEC=json.loads((ROOT/'signs/ANALYZED_M_REGISTRY.json').read_text(encoding='utf-8'))
OUT=ROOT/'signs/MASTER_REGISTRY.csv'
def deep_tags(n:int)->list[str]:
    tags=[]
    for item in SPEC['deep_analysis_sets']:
        if n in item.get('ids',[]): tags.append(item['kind'])
        if 'range' in item and item['range'][0]<=n<=item['range'][1]: tags.append(item['kind'])
    return sorted(set(tags))
def main()->None:
    rows=[]
    for n in range(1,418):
        tags=deep_tags(n)
        rows.append({
          'hua_id':f'HUA-SIGN-{n:03d}','mahadevan_id':f'M{n:03d}',
          'catalogue_scope_status':'DECLARED',
          'individual_analysis_status':'SOURCE_ANALYSIS_LOCATED' if tags else 'NOT_YET_VERIFIED',
          'deep_analysis':';'.join(tags),'structural_status':'TO_AUDIT',
          'phonetic_status':'HYPOTHESIS_OR_UNKNOWN','semantic_status':'HYPOTHESIS_OR_UNKNOWN',
          'translation_status':'NOT_CERTIFIED','certification_gate':'K1/K2'})
    with OUT.open('w',encoding='utf-8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys()); w.writeheader(); w.writerows(rows)
    print(f'generated {len(rows)} sign records -> {OUT}')
if __name__=='__main__': main()
