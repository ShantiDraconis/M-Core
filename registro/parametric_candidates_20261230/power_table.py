import json,sympy as s
from pathlib import Path
p=Path(__file__).parent;d=json.loads((p/'INTERSECTIONS_EXACT.json').read_text())
rows=[]
def canon(v): return s.simplify(s.expand_complex(s.expand(v)))
for conf in d['six_components']:
 A,B,C,D,E,F=map(s.sympify,conf);S=[s.Integer(2),C];T=[s.Integer(0),E]
 for n in range(2,11):
  ss=canon(C*S[-1]-D*S[-2]);tt=canon(C*T[-1]-D*T[-2]);assert canon(ss-A**n-B**n)==0 and canon(tt-A**n+B**n)==0
  S.append(ss);T.append(tt)
 rows.append({'A':str(A),'B':str(B),'C':str(C),'D':str(D),'E':str(E),'F':str(F),'S':[str(canon(v)) for v in S],'T':[str(canon(v)) for v in T]})
counts=[{'order':n,'sum_distinct':len({r['S'][n] for r in rows}),'difference_distinct':len({r['T'][n] for r in rows})} for n in range(2,11)]
result={'scope':'23 sample configurations, not exhaustive of continuous branches; no original-domain constants or outputs assumed','components_count':len(rows)*9*2,'sample_count':len(rows),'orders':list(range(11)),'counts':counts,'sum_counts_by_order_total':sum(x['sum_distinct'] for x in counts),'difference_counts_by_order_total':sum(x['difference_distinct'] for x in counts),'rows':rows}
(p/'POWER_SUM_DIFFERENCE_EXACT.json').write_text(json.dumps(result,indent=2)+'\n')
print(counts,result['sum_counts_by_order_total'],result['difference_counts_by_order_total'])
