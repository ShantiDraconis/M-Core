import mpmath as mp
mp.mp.dps=30
def rs(t):
    t=mp.mpf(t); a=mp.sqrt(t/(2*mp.pi)); N=int(mp.floor(a)); z=1-2*(a-N)
    G=mp.pi**(-(mp.mpf(1)/2+1j*t)/2)*mp.gamma((mp.mpf(1)/2+1j*t)/2)  # Gammaℝ
    w=G/abs(G)
    S=sum(mp.e**(-1j*t*mp.log(k))/mp.sqrt(k) for k in range(1,N+1))
    corr=(-1)**(N+1)*mp.cos(mp.pi/2*(z**2+mp.mpf(3)/4))/(mp.cos(mp.pi*z)*mp.sqrt(a))
    main=2*mp.re(S*w)+corr
    Z=mp.siegelz(t)
    return Z,main,abs(Z-main),mp.mpf(127)/1000*t**(-mp.mpf(3)/4)
for t in [200,500,1000,5000,14.134725*100,20000]:
    Z,m,e,b=rs(t); print(t, mp.nstr(Z,10), mp.nstr(m,10), mp.nstr(e,5), mp.nstr(b,5), e<=b)
