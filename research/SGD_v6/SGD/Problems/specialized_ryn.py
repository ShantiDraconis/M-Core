"""SGD specialist engines: exact finite certificates, no terminal-proof promotion.

The outputs are independently checkable arithmetic certificates with explicit
domains and residuals.  They are not certificates of RH, 4D YM or global NS.
Only integers, Fraction objects and exact rational strings are admitted.
"""
from fractions import Fraction
from dataclasses import dataclass

F = Fraction

def rational(x):
    if isinstance(x, bool) or not isinstance(x, (int, str, Fraction)):
        raise TypeError("exact rational int, Fraction, or string required")
    return F(x)

def _nat(x, name="index"):
    if isinstance(x,bool) or not isinstance(x,int) or x<0:
        raise ValueError(f"{name} must be a nonnegative integer")
    return x

def _dot(x,y):
    return sum((a*b for a,b in zip(x,y)),F(0))

def gram_compression(G,b,target_norm_sq=1):
    """PSD Gram compression by exact Schur elimination, including singular cases.

    Inputs are rational entries of an *augmented* Gram matrix
       [[G,b],[b.T,target_norm_sq]].
    PSD is checked by exact elimination, not taken as a flag. Coefficients
    are a particular minimizer if G is singular; the defect is unique.
    """
    G=[[rational(x) for x in row] for row in G]
    b=[rational(x) for x in b]; target=rational(target_norm_sq)
    n=len(b)
    if len(G)!=n or any(len(row)!=n for row in G):
        raise ValueError("Gram dimensions must match b")
    if any(G[i][j]!=G[j][i] for i in range(n) for j in range(n)):
        raise ValueError("Gram must be symmetric")
    A=[row+[b[i]] for i,row in enumerate(G)]+[b+[target]]
    steps=[]; rows=[]
    for i in range(n):
        s=A[i][i]; u=A[i][n]; old=A[n][n]
        if s<0: raise ValueError("Gram is not PSD: negative pivot")
        row=A[i][i+1:n]; rows.append((s,row[:],u))
        if s==0:
            if any(A[i][j]!=0 for j in range(i+1,n+1)):
                raise ValueError("Gram is not PSD: nonzero zero-pivot row")
            loss=F(0)
        else:
            loss=u*u/s
            for j in range(i+1,n+1):
                for k in range(i+1,n+1):
                    A[j][k]-=A[j][i]*A[i][k]/s
        steps.append({"basis_index":i,"pivot":s,"coupling":u,"loss":loss,
                      "defect_before":old,"defect_after":A[n][n],
                      "row":row[:]})
    D=A[n][n]
    if D<0: raise ValueError("augmented Gram is not PSD: negative residual")
    c=[F(0)]*n
    for i in reversed(range(n)):
        s,row,u=rows[i]
        if s: c[i]=(u-_dot(row,c[i+1:]))/s
    equation=[_dot(row,c)-bi for row,bi in zip(G,b)]
    expression=target-2*_dot(b,c)+_dot(c,[_dot(row,c) for row in G])
    if any(equation) or expression!=D or target-sum((s["loss"] for s in steps),F(0))!=D:
        raise ArithmeticError("internal certificate inconsistency")
    return {"scope":"FINITE_RATIONAL_GRAM_NOT_RH",
            "gram":G,"target_inner_products":b,"target_norm_sq":target,
            "coefficients":c,"defect":D,
            "rank":sum(s["pivot"]>0 for s in steps),
            "normal_equation_residual":equation,
            "steps":steps,"psd_augmented":True,
            "terminal_claim":False}

def _rh_indices(indices):
    ii=[_nat(i,"Báez-Duarte index") for i in indices]
    if any(i==0 for i in ii): raise ValueError("indices must be positive")
    return ii

def rh_tail_gram(indices,M=1):
    """Exact integral ∫_M^∞ ρ_i ρ_j dt = 1/(ijM), valid M≥1."""
    ii=_rh_indices(indices); M=rational(M)
    if M<1: raise ValueError("upper tail formula requires M≥1")
    return [[F(1,i*j)/M for j in ii] for i in ii]

def rh_tail_energy(indices,coefficients,M=1):
    """No information discarded: exact tail from signed sum of coefficients."""
    ii=_rh_indices(indices); cc=[rational(c) for c in coefficients]; M=rational(M)
    if len(ii)!=len(cc) or M<1: raise ValueError("tail dimensions or cutoff")
    S=sum((c/i for c,i in zip(cc,ii)),F(0))
    return S*S/M

def rh_residual_integral(indices,coefficients,lower,upper=1,*,max_segments=100000):
    """Actual finite interval integral for rho_k(t)={1/(kt)}, chi=1_(0,1].

    Keeps the exact rational part and rational coefficients of log(rational).
    No logarithms are rounded.  The omitted lower tail is a nonnegative
    bounded unknown; upper tail is exact, not a truncation.
    """
    ii=_rh_indices(indices); cc=[rational(c) for c in coefficients]
    lo=rational(lower); hi=rational(upper)
    _nat(max_segments,"max_segments")
    if len(ii)!=len(cc) or not (0<lo<hi and hi>=1):
        raise ValueError("require 0<lower<upper, upper≥1 and matching inputs")
    points={lo,hi}
    if lo<1<hi: points.add(F(1))
    for i in ii:
        # interior points t=1/(i n); bound n explicitly before enumerating.
        low_n=(F(1,i)/hi).__floor__()+1
        high_n=(F(1,i)/lo).__ceil__()-1
        if high_n-low_n+1>max_segments:
            raise ValueError("interval cutoffs exceed explicit segment budget")
        for n in range(max(1,low_n),high_n+1):
            points.add(F(1,i*n))
            if len(points)-1>max_segments:
                raise ValueError("segment budget exceeded")
    if len(points)-1>max_segments:
        raise ValueError("segment budget exceeded")
    points=sorted(points); exact=F(0); logterms={}; pieces=[]
    B=-sum((c/i for c,i in zip(cc,ii)),F(0))
    for a,b in zip(points,points[1:]):
        mid=(a+b)/2
        floors=[(F(1,i)/mid).__floor__() for i in ii]
        A=F(int(mid<=1))+sum((c*j for c,j in zip(cc,floors)),F(0))
        rp=A*A*(b-a)+B*B*(1/a-1/b)
        lc=2*A*B; arg=b/a
        exact+=rp
        logterms[arg]=logterms.get(arg,F(0))+lc
        pieces.append({"left":a,"right":b,"floors":floors,
                       "constant":A,"inverse_coefficient":B,
                       "rational_part":rp,"log_coefficient":lc,"log_argument":arg})
    tail=rh_tail_energy(ii,cc,hi)
    return {"scope":"FINITE_INTERVAL_ACTUAL_RHO_NOT_RH",
            "indices":ii,"coefficients":cc,"lower":lo,"upper":hi,
            "breakpoints":points,"pieces":pieces,
            "rational_part":exact,
            "logs":sorted(((v,k) for k,v in logterms.items() if v),key=lambda x:x[1]),
            "tail_above_upper":tail,
            "tail_signed_coefficient":-B,
            "missing_below_lower_exact_status":"UNKNOWN_NONNEGATIVE",
            "missing_below_lower_bound":lo*(1+sum(map(abs,cc),F(0)))**2,
            "terminal_claim":False}

class FiniteSpectralMeasure:
    """Positive atomic rational measure, not an interacting 4D QFT.

    Zero exclusion is always named and explicit. For a faithful vacuum
    projection, a separate theorem must identify the zero-energy subspace.
    """
    def __init__(self,atoms):
        merged={}
        for energy,weight in atoms:
            energy,weight=rational(energy),rational(weight)
            if energy<0 or weight<0:
                raise ValueError("nonnegative energies and weights required")
            merged[energy]=merged.get(energy,F(0))+weight
        self.atoms=tuple(sorted((e,w) for e,w in merged.items() if w))
    def _atoms(self,excluded_zero=False):
        if not isinstance(excluded_zero,bool): raise TypeError("explicit zero flag required")
        return tuple((e,w) for e,w in self.atoms if not (excluded_zero and e==0))
    def full_gap(self):
        return min((e for e,w in self.atoms),default=None)
    def excitation_gap(self):
        return min((e for e,w in self._atoms(True)),default=None)
    def mass_below(self,m,excluded_zero=False):
        m=rational(m)
        return sum((w for e,w in self._atoms(excluded_zero) if e<m),F(0))
    def check_gap(self,m,excluded_zero=False):
        m=rational(m); atoms=self._atoms(excluded_zero)
        below=[(e,w) for e,w in atoms if e<m]
        return {"scope":"FINITE_ATOMIC_MEASURE_NOT_YM","zero_energy_excluded":excluded_zero,
                "support_nonempty":bool(atoms),"proposed_m":m,
                "gap":min((e for e,w in atoms),default=None),
                "mass_below":sum((w for e,w in below),F(0)),
                "witness_atoms":below,"holds":not below,
                "terminal_claim":False}
    def qk(self,m,k,scale,excluded_zero=False):
        """Q_k(m,L)=∫(λ-m)(1-λ/L)^(2k) dμ, exact polynomial test.

        If support ≥m then every Q_k≥0. Conversely finite positive
        mass below m implies Q_k<0 eventually for L>max support.
        The test is not substituted for the continuum spectral criterion.
        """
        m,L=rational(m),rational(scale); k=_nat(k,"k")
        atoms=self._atoms(excluded_zero)
        if L<=0 or any(e>=L for e,w in atoms):
            raise ValueError("scale must strictly exceed all included energies")
        return sum((w*(e-m)*(1-e/L)**(2*k) for e,w in atoms),F(0))
    def find_negative_q(self,m,scale,excluded_zero=False,max_k=4096):
        m,L=rational(m),rational(scale); max_k=_nat(max_k,"max_k")
        self.qk(m,0,L,excluded_zero) # validate
        atoms=self._atoms(excluded_zero)
        if not any(e<m for e,w in atoms):
            return {"status":"NO_MASS_BELOW","scope":"FINITE_ATOMIC_MEASURE_NOT_YM",
                    "terminal_claim":False}
        # For finite support, the smallest atom dominates all positive terms.
        # Retain exact bound and search by doubling under an explicit budget.
        e0,w0=atoms[0]
        negative_mass=w0*(m-e0); r0=1-e0/L
        pos=[(e,w) for e,w in atoms if e>m]
        positive_budget=sum((w*(e-m) for e,w in pos),F(0))
        ratio=max(((1-e/L)/r0 for e,w in pos),default=F(0))
        k=0
        while True:
            upper= r0**(2*k)*(positive_budget*ratio**(2*k)-negative_mass)
            q=self.qk(m,k,L,excluded_zero)
            if q>upper: raise ArithmeticError("finite spectral bound failed")
            if q<0:
                return {"status":"NEGATIVE_Q_WITNESS","scope":"FINITE_ATOMIC_MEASURE_NOT_YM",
                        "k":k,"q":q,"upper_bound":upper,"proposal":m,
                        "scale":L,"zero_energy_excluded":excluded_zero,
                        "negative_weighted_gap":negative_mass,
                        "positive_budget":positive_budget,"ratio_bound":ratio,
                        "witness_atom":(e0,w0),"terminal_claim":False}
            if k>=max_k:
                return {"status":"SEARCH_LIMIT_WITH_MASS_BELOW","k":k,"q":q,
                        "scope":"FINITE_ATOMIC_MEASURE_NOT_YM","terminal_claim":False}
            k=min(max_k,max(1,2*k))

@dataclass(frozen=True)
class SpectralMode:
    radius: Fraction
    direction: tuple
    weight: Fraction
    def __init__(self,radius,direction,weight):
        r,w=rational(radius),rational(weight); n=tuple(map(rational,direction))
        if r<0 or w<0 or len(n)!=3 or _dot(n,n)!=1:
            raise ValueError("nonnegative radius/weight and rational unit direction")
        object.__setattr__(self,"radius",r);object.__setattr__(self,"direction",n)
        object.__setattr__(self,"weight",w)

def ns_spectral_decomposition(modes):
    """Finite rational radial and direction-resolved moment certificate."""
    modes=tuple(modes)
    if any(not isinstance(m,SpectralMode) for m in modes):
        raise TypeError("SpectralMode objects required")
    moments={k:sum((m.weight*m.radius**k for m in modes),F(0)) for k in range(5)}
    A,X,E,P=moments[0],moments[1],moments[2],moments[4]
    radial=A*E-X*X
    radial_pairs=sum((a.weight*b.weight*(a.radius-b.radius)**2
                      for i,a in enumerate(modes) for b in modes[i+1:]),F(0))
    # Origin has no physical direction; retain its weight but exclude it
    # explicitly from direction-dependent moments.
    directional=tuple(m for m in modes if m.radius>0)
    directional_mass=sum((m.weight for m in directional),F(0))
    origin_mass=A-directional_mass
    mean=[sum((m.weight*m.direction[j] for m in directional),F(0)) for j in range(3)]
    angular=directional_mass**2-_dot(mean,mean)
    axial=sum((a.weight*b.weight*(1-_dot(a.direction,b.direction)**2)
               for a in directional for b in directional),F(0))
    angular_pairs=sum((a.weight*b.weight*sum(((u-v)**2 for u,v in zip(a.direction,b.direction)),F(0))
                      for i,a in enumerate(directional) for b in directional[i+1:]),F(0))
    if radial!=radial_pairs or angular!=angular_pairs or min(radial,angular,axial)<0:
        raise ArithmeticError("moment identities failed")
    return {"scope":"FINITE_SPECTRAL_MODES_NOT_NAVIER_STOKES_PDE",
            "modes":[{"radius":m.radius,"direction":m.direction,"weight":m.weight} for m in modes],
            "moments":moments,"energy":A,"critical_moment":X,"enstrophy":E,"palinstrophy":P,
            "radial_variance":radial,"radial_pair_sum":radial_pairs,
            "origin_mass_direction_excluded":origin_mass,"directional_mass":directional_mass,
            "weighted_direction_sum":mean,"angular_vector_variance":angular,
            "angular_pair_sum":angular_pairs,"angular_axial_variance":axial,
            "interpolation_gap":A*E-X*X,"terminal_claim":False}

def ns_high_frequency_counterexample(N):
    """Conjugate directions, polarization e_y transverse to k=(±N,0,0).
    A=1/N→0+, X=1, E=N→∞. Not a time-dependent PDE solution.
    """
    N=_nat(N,"frequency")
    if N==0: raise ValueError("frequency positive")
    r=ns_spectral_decomposition([SpectralMode(N,(1,0,0),F(1,2*N)),
                                 SpectralMode(N,(-1,0,0),F(1,2*N))])
    r.update({"polarizations":[(0,1,0),(0,1,0)],
              "trajectory_order":{"energy":"N^-1","enstrophy":"N","critical_moment":"1"},
              "counterexample_to":"small energy alone implies bounded enstrophy"})
    return r

def ns_scalar_blowup_counterexample(h):
    """Exact rational sample along A=4h, E=1/h, T=1-h², h→0+.

    ν=1, energy law A'+2E=0 and A P=E² are preserved.
    The model does not satisfy or claim to solve the Navier–Stokes PDE.
    """
    h=rational(h)
    if not 0<h<=1: raise ValueError("h in (0,1]")
    A=4*h; E=1/h; P=1/(4*h**3)
    dA=-2/h; dE=1/(2*h**3)
    return {"scope":"SCALAR_MODEL_NOT_PDE","h":h,"time":1-h*h,
            "energy":A,"enstrophy":E,"palinstrophy":P,
            "energy_derivative":dA,"enstrophy_derivative":dE,
            "energy_balance_residual":dA+2*E,"interpolation_residual":A*P-E*E,
            "derivative_relation_residual":dE-2*P,
            "orders":{"energy":"4h→0+","enstrophy":"h^-1→+∞","palinstrophy":"(1/4)h^-3→+∞"},
            "terminal_claim":False}
