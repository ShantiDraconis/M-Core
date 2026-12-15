# Auditoria E1 na zeta: disco histórico

## Resultado local

No disco fechado \(\lvert s-(3/4+10i)\rvert\le 1/8\), a parte real de \(\zeta(s)\) é maior que \(1{,}1648\), por aritmética intervalar e uma cota explícita do resto. Logo não existe zero no disco. No centro \(c\), \(\Re\zeta(c)>1{,}45\) e \(|\zeta'(c)|<0{,}356\). Portanto \(2|\zeta(c)|>2{,}9\), mas \(r|\zeta'(c)|<0{,}0445\): nem a condição necessária com \(L=0\) do [teste E1](https://github.com/ShantiDraconis/M-Core/blob/e9bb8ca3d17e0934fd456b365379a6b948c55d11/atk-kernel/ATK/ZeroClasses/Forcar.lean#L178-L225) passa para a zeta. Qualquer \(L\) admissível é não negativo, pois a cota da variação da derivada já inclui o centro.

O polinômio auxiliar do mesmo arquivo não é a zeta. Este resultado exclui o disco, não prova nem refuta RH e não certifica a prova externa.

## Método

Aplicamos [Euler–Maclaurin](https://dlmf.nist.gov/25.2#iii) com \(N=32\), escrevendo
\[
\zeta(s)=\sum_{n=1}^{N-1} n^{-s} + \frac{N^{1-s}}{s-1}
+\frac12N^{-s}+\frac{s}{12}N^{-s-1}+R(s).
\]
O resto é \(-\tfrac12s(s+1)\int_N^\infty \widetilde B_2(x)x^{-s-2}\,dx\), com \(\lvert\widetilde B_2\rvert\le1/6\). Para \(\beta=\Re s\), temos
\[
|R(s)|\le\frac{|s(s+1)|}{12}\frac{N^{-\beta-1}}{\beta+1}.
\]
A derivação sob a integral converge localmente para \(\Re s>-1\) e dá
\[
|R'(s)|\le\frac{N^{-\beta-1}}{12}\left[
\frac{|2s+1|}{\beta+1}+
|s(s+1)|\left(\frac{\log N}{\beta+1}+\frac1{(\beta+1)^2}\right)\right].
\]
O quadrado \([20/32,28/32]\times[316/32,324/32]\) contém o disco. Cada uma de suas 64 caixas fechadas recebe uma cota inferior para \(\Re\zeta\), subtraindo a cota superior de \(|R|\). O raio, centro e extremos são diádicos exatos. As cotas curtas acima arredondam para fora os resultados obtidos. Execução com Python e mpmath 1.3.0, precisão intervalar de 45 dígitos, sem Lean nem Railway.

## Reprodução

Salve o código abaixo em um arquivo Python e execute com mpmath 1.3.0.

```python
#!/usr/bin/env python3
"""Reproduce the E1 audit for zeta on |s-(3/4+10i)| <= 1/8."""
from mpmath import iv
iv.dps = 45
N = 32
logs = {n: iv.ln(n) for n in range(1, N+1)}
lnN = logs[N]
r = iv.mpf(1)/8

def mag_upper(z):
    return abs(z).b

def em(s, derivative=False):
    b = s.real.a
    n_m_s = iv.exp(-s*lnN)
    p = N*n_m_s/(s-1)
    pol = s*n_m_s/(12*N)
    leading = iv.mpc(0)
    for n in range(1, N):
        l = logs[n]
        q = iv.exp(-s*l)
        leading += -l*q if derivative else q
    base = iv.exp((-b-1)*lnN)/12
    if derivative:
        main = leading - p*(lnN + 1/(s-1)) - lnN*n_m_s/2 + (1-s*lnN)*n_m_s/(12*N)
        err = base*(mag_upper(2*s+1)/(b+1) + mag_upper(s*(s+1))*(lnN/(b+1)+1/(b+1)**2))
    else:
        main = leading+p+n_m_s/2+pol
        err = base*mag_upper(s*(s+1))/(b+1)
    return main, err.b

def certify():
    c = iv.mpc(iv.mpf(3)/4, 10)
    value, err = em(c)
    deriv, derr = em(c, derivative=True)
    low = (value.real.a-err).a
    up = (mag_upper(deriv)+derr).b
    assert low > iv.mpf('1.45') and up < iv.mpf('0.356')
    assert 2*low > r*up
    # Cover a square that contains the closed disk, with exact dyadic endpoints.
    minimum = None
    for a in range(8):
        for b in range(8):
            x = iv.mpf([(20+a)/32, (21+a)/32])
            y = iv.mpf([(316+b)/32, (317+b)/32])
            val, er = em(iv.mpc(x,y))
            lo = (val.real.a-er).a
            assert lo > iv.mpf('1.1648'), (a,b,lo)
            if minimum is None or lo < minimum:
                minimum = lo
    print('center Re(zeta) lower bound:', low)
    print('center |zeta prime| upper bound:', up)
    print('uniform Re(zeta) lower bound over 64 boxes:', minimum)
    print('E1 rejected; no zero anywhere in this closed disk.')

if __name__ == '__main__':
    certify()
```

```text
center Re(zeta) lower bound: [1.4501769310005235362802132028354655457227756500751, 1.4501769310005235362802132028354655457227756500751]
center |zeta prime| upper bound: [0.35595434529652549507060235683731950377823040120544, 0.35595434529652549507060235683731950377823040120544]
uniform Re(zeta) lower bound over 64 boxes: [1.1648859072814023147809607368552340328130956515565, 1.1648859072814023147809607368552340328130956515565]
E1 rejected; no zero anywhere in this closed disk.
1.3.0
```
