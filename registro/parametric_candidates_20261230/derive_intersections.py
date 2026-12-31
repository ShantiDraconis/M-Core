import itertools,json,sympy as s
from pathlib import Path
x,w=s.symbols('xi omega')
F=[x-1,x*(w-1),x,x*w-1,x-2,w-x,x+1-x*w,(x+1)*w-x,x*w-x+1,x*(w-1)*(w+1),(x-1)*w-x]
names=['A=B','A=D or A=F (equivalent on omega!=0)','B=C','B=D','B=E','B=F','C=D','C=F','D=E','D=F','E=F']
pair_table=[];pts=set();curves=[]
def root(u):return s.simplify(s.expand_complex(u))
def fmt(u):return str(s.factor(u))
def arr(p):return [str(s.simplify(v)) for v in p]
for i,j in itertools.combinations(range(11),2):
 a,b=F[i],F[j];g=s.gcd(a,b)
 if s.total_degree(g)>0: curves.append((i+1,j+1,fmt(g)))
 aa,bb=s.cancel(a/g),s.cancel(b/g)
 sol=s.solve_poly_system([aa,bb],x,w) or []
 valid=[]
 for xx,ww in sol:
  xx,ww=root(xx),root(ww)
  assert s.simplify(F[i].subs({x:xx,w:ww}))==0 and s.simplify(F[j].subs({x:xx,w:ww}))==0
  if ww!=0: pts.add((xx,ww));valid.append((xx,ww))
 pair_table.append({'K_i':i+1,'K_j':j+1,'common_factor':fmt(g),'isolated_candidates_after_common_factor_removed':sorted([arr(p) for p in valid]),'excluded_omega_zero':[arr(p) for p in sol if p[1]==0]})
isolated={p for p in pts if p[0]!=0 and p[1]!=1}
samples=pts|{(s.Integer(0),s.Integer(-1)),(s.Integer(0),s.Integer(1))}
def six(p):
 a,b=p;return tuple(map(s.simplify,(a*b,b,(a+1)*b,a*b*b,(a-1)*b,a)))
samples6=[six(p) for p in samples]
vals={root(v) for t in samples6 for v in t}
assert len(pair_table)==55 and len(isolated)==19 and len(samples)==23 and len(vals)==35
assert all(s.simplify(a+b-c)==0 and s.simplify(a*b-d)==0 and s.simplify(a-b-e)==0 and s.simplify(a-b*f)==0 for a,b,c,d,e,f in samples6)
T=s.symbols('T')
Q=s.expand(s.prod(T-v for v in vals))
assert Q.is_polynomial(T) and all(c.is_Rational for c in s.Poly(Q,T).all_coeffs())
num=s.Poly(Q,T).clear_denoms()
data={'scope':'11 relations inferred from the prior 15 pair comparisons, merging A=D and A=F under omega !=0. Exact symbolic calculation, not enumeration of original two-dimensional solution space.','relations':[{'id':f'K{i+1:02d}','meaning':names[i],'equation':fmt(f)+' = 0'} for i,f in enumerate(F)],'pairs_count':55,'pair_table':pair_table,'common_components':curves,'continuous_families':[{'xi':0,'omega':'arbitrary nonzero complex number'},{'xi':'arbitrary complex number','omega':1}],'isolated_points_outside_continuous_components':sorted([arr(p) for p in isolated]),'isolated_count':len(isolated),'finite_sample_points':sorted([arr(p) for p in samples]),'sample_count':len(samples),'six_components':[arr(six(p)) for p in sorted(samples,key=str)],'distinct_sample_values':sorted([str(v) for v in vals]),'distinct_sample_values_count':len(vals),'rational_sample_values_count':sum(v.is_Rational for v in vals),'irrational_real_sample_values_count':sum(v.is_real and not v.is_Rational for v in vals),'nonreal_sample_values_count':sum(v.is_real==False for v in vals),'monic_aggregate_coefficients_descending':[str(c) for c in s.Poly(Q,T).all_coeffs()],'integer_polynomial_denominator':str(num[0]),'integer_coefficients_descending':[str(c) for c in num[1].all_coeffs()],'qualification':'35 values exhaust the selected 23 point representatives only; two continuous components supply infinitely many further values. 19 isolated points lie outside the continuous components.'}
common={(i,j) for i,j,_ in data['common_components']}
status={'continuous':0,'nonempty_finite':0,'empty_outside_omega_zero':0}
for row in data['pair_table']:
 k=(row['K_i'],row['K_j'])
 if k in common: status['continuous']+=1
 elif row['isolated_candidates_after_common_factor_removed']:status['nonempty_finite']+=1
 else: status['empty_outside_omega_zero']+=1
data['pair_classification']=status
rows=data['six_components']
data['individual_sample_values']={k:sorted(set(r[i] for r in rows)) for i,k in enumerate('ABCDEF')}
data['individual_sample_counts']={k:len(v) for k,v in data['individual_sample_values'].items()}
data['sample_points_on_continuous_components']=len(data['finite_sample_points'])-len(data['isolated_points_outside_continuous_components'])
data['origin_note']='Each displayed finite value is only a projection of selected sample points. The full intersection set contains two continuous components; projecting each component gives an infinite family.'
Path(__file__).with_name('INTERSECTIONS_EXACT.json').write_text(json.dumps(data,indent=2)+'\n')
print({k:data[k] for k in ('pairs_count','common_components','isolated_count','sample_count','distinct_sample_values_count','rational_sample_values_count','irrational_real_sample_values_count','nonreal_sample_values_count','integer_polynomial_denominator')})
