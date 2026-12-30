import sympy as s
from itertools import combinations
import json
x,w=s.symbols('x w')
F=[x,x-1,x-2,w-1,w+1,x*w-1,w-x,x*(w-1)-1,(x+1)*w-x,x*(1-w)-1,(x-1)*w-x]
def norm(v): return s.simplify(s.expand_complex(v))
pairs=[]; roots=set(); pts=set()
for i,j in combinations(range(11),2):
    f,g=F[i],F[j]
    assert s.gcd(f,g)==1
    res=s.factor(s.resultant(f,g,w))
    sols=s.solve([f,g],(x,w),dict=True)
    valid=[]
    for d in sols:
        assert x in d and w in d
        a,b=map(norm,(d[x],d[w]))
        if b==0: continue
        assert not (a.free_symbols or b.free_symbols)
        assert all(norm(k.subs({x:a,w:b}))==0 for k in (f,g))
        valid.append((a,b));pts.add((a,b));roots.add(a)
    pairs.append({'ids':[i+1,j+1],'resultant':str(res),'solutions':[[str(a),str(b)] for a,b in valid]})
vec=[tuple(map(norm,(a*b,b,(a+1)*b,a*b*b,(a-1)*b,a))) for a,b in sorted(pts,key=str)]
assert all(all(norm(k)==0 for k in (A+B-C,A*B-D,A-B-E,A/B-F)) for A,B,C,D,E,F in vec)
vals=[set(v[k] for v in vec) for k in range(6)]
# Derive eliminant from exact candidate values, not assumed constants.
eliminant=s.factor(s.Poly(s.prod(x-a for a in roots).expand(),x,extension=True).as_expr())
print('empty',sum(not p['solutions'] for p in pairs),'points',len(pts),'counts',list(map(len,vals)),'scalar',len(set.union(*vals)),'eliminant',eliminant)
json.dump({'schema':'finite_auxiliary_pair_system_v2','equations':list(map(str,F)),'pairs':pairs,'empty':sum(not p['solutions'] for p in pairs),'points':len(pts),'counts':list(map(len,vals)),'scalar_count':len(set.union(*vals)),'eliminant':str(eliminant),'vectors':[list(map(str,v)) for v in vec]},open('roundnew/PAIR_AUDIT_V2.json','w'),indent=2)
