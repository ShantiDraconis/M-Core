"""Exact finite research operations for A37--A42. No terminal certification."""
from fractions import Fraction as F
from math import gcd


def residual_upper(c, J):
    """Upper bound for genuine residualSq, using rational interval maxima."""
    c = tuple(F(x) for x in c)
    if type(J) is not int or J < 1:
        raise ValueError('J must be a positive integer')
    S = sum((a / k for k, a in enumerate(c, 1)), F(0))
    tail = S*S
    head = (1 + sum(map(abs, c)))**2 / F(J+1)
    middle = F(0)
    for j in range(1, J+1):
        A = 1 + sum(a*(j//k) for k, a in enumerate(c, 1))
        left, right = A-S*j, A-S*(j+1)
        middle += max(left*left, right*right)/F(j*(j+1))
    return tail+head+middle


def witnesses(J=64, N=6):
    """Greedy finite coordinate search; zero extension is always retained."""
    if type(N) is not int or N < 1:
        raise ValueError('N must be positive')
    c = []
    rows = []
    previous = F(1)
    for n in range(1,N+1):
        c.append(F(0))
        best = residual_upper(c,J)
        for step in [F(1,2),F(1,4),F(1,8),F(1,16)]:
            for k in range(n):
                for direction in [-1,1]:
                    trial = c.copy(); trial[k] += direction*step
                    value = residual_upper(trial,J)
                    if value < best:
                        c,best = trial,value
        assert best <= previous
        previous = best
        rows.append({'N':n,'coefficients':list(map(str,c)), 'upper_exact':str(best), 'upper_decimal_display':float(best)})
    return rows


def contraction(L,q,x0,n):
    L,q,x0 = map(F,(L,q,x0))
    if not (0 <= L <= x0 and 0 <= q < 1 and type(n) is int and n >= 0):
        raise ValueError('outside contraction domain')
    x=x0
    for _ in range(n): x=L+q*(x-L)
    assert x==L+q**n*(x0-L)
    return x


def synthesis(facts,rules):
    """Forward chaining of explicit AND-premise rules; never assumes a target."""
    known=set(facts); trace=[]
    changed=True
    while changed:
        changed=False
        for premises,conclusion,source in rules:
            if conclusion not in known and set(premises)<=known:
                known.add(conclusion); trace.append({'premises':list(premises),'conclusion':conclusion,'source':source}); changed=True
    return {'derived':sorted(known),'trace':trace}


def run():
    rows=witnesses()
    assert residual_upper([],64)==1
    for row in rows:
        assert residual_upper(row['coefficients'],64)==F(row['upper_exact'])
    cases=0
    for L in [F(0),F(1,4),F(1,2)]:
        for q in [F(0),F(1,2),F(3,4),F(9,10)]:
            for n in range(21):
                contraction(L,q,1,n);cases+=1
    rules=[(('RH_accuracy',),'RH_DN_zero','RiemannConcrete: infimum argument'),(('RH_DN_zero',),'RH','NecessidadeRH.rh_iff_DN.mpr'),(('Beal_old',),'Beal_final','BealProducerComparison.old_implies_final'),(('Beal_final','B8'),'Beal_old','BealProducerComparison.final_implies_old_of_B8'),(('Beal_old','B2'),'Beal','Conditional.Beal.beal_conditional')]
    assert not synthesis([],rules)['derived']
    assert 'Beal' not in synthesis(['Beal_final','B8'],rules)['derived']
    assert 'Beal' in synthesis(['Beal_final','B8','B2'],rules)['derived']
    assert 'RH' in synthesis(['RH_accuracy'],rules)['derived']
    # Exact finite checks of the tail moment: S is unchanged by zero extension.
    for row in rows:
        c=list(map(F,row['coefficients']))
        S=sum((a/k for k,a in enumerate(c,1)),F(0))
        assert S==sum((a/k for k,a in enumerate(c+[F(0)],1)),F(0))
        row['tail_moment']=str(S); row['tail_energy']=str(S*S)
    return {'A38':{'actual_initial_facts':[], 'actual':synthesis([],rules),'conditional_example':synthesis(['Beal_final','B8','B2'],rules),'rules':rules},'A39':{'invariant':'tail moment under zero extension; exact tail integral S^2','checks':len(rows)},'A40':{'exact_checks':cases,'zero_floor_n20':str(contraction(0,F(1,2),1,20)),'positive_floor_n20':str(contraction(F(1,4),F(1,2),1,20)),'scope':'model recurrence only; not an estimate on DN'},'A42':{'J':64,'witnesses':rows,'scope':'exact finite upper bounds on DN; no proof of convergence to zero'},'certificate_issued':False}


if __name__=='__main__':
    import json
    print(json.dumps(run(),indent=2))
