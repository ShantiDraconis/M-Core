#!/usr/bin/env python3
"""Generate Section 2 ("The proposed approach") of the seven solution articles.

The prose of each subsection 2.1 is written in this file from the repository material and cites
declarations by name; everything else is generated at the pinned commit:
  - the exact Lean statement of each key lemma and open step (from the source at PIN),
  - its state in atk-kernel/FINAL_ROOT/FINAL_ROOT.json and, where the registry disagrees,
    in registro/GLOBAL_STATE.json,
  - the verified reductions that consume each open step (links whose `depende` contains it),
  - the reverse-oracle record of each field of ClosedMathReal.Lacunas (registro/ORACULO_REVERSO.json).

Usage: python3 gen_secao2.py PIN
"""
import json, re, subprocess, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import estado_hoje

PIN = sys.argv[1]
ROOT = subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True).stdout.strip()
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gerado')


def show(p, rev=PIN):
    r = subprocess.run(['git', '-C', ROOT, 'show', f'{rev}:{p}'], capture_output=True)
    return r.stdout.decode('utf-8', 'replace') if r.returncode == 0 else None


PINFULL = subprocess.run(['git', '-C', ROOT, 'rev-parse', PIN], capture_output=True, text=True).stdout.strip()
FR = json.loads(show('atk-kernel/FINAL_ROOT/FINAL_ROOT.json'))
GS = json.loads(show('registro/GLOBAL_STATE.json'))
OR = json.loads(show('registro/ORACULO_REVERSO.json'))
BY = {e['id']: e for e in FR['elos']}
H = estado_hoje.load(ROOT)
GS_STATE = H['gs'] if H else GS
SPIN = (H['commit'] if H else PINFULL)[:7]

DECL = r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|axiom|instance|opaque)\s+'


def statement(path, name):
    src = show(path)
    if src is None:
        raise SystemExit(f'missing {path} at {PIN}')
    L = src.split('\n')
    parts = name.split('.')
    for k in range(len(parts)):
        t = '.'.join(parts[k:])
        pat = re.compile(DECL + re.escape(t) + r'(?![\w.\'])')
        hits = [i for i, l in enumerate(L) if pat.search(l)]
        if len(hits) == 1 or (hits and k == len(parts) - 1):
            i = hits[0]
            kind = pat.search(L[i]).group(1)
            out = []
            for j in range(i, min(i + 25, len(L))):
                l = L[j]
                if j > i and (re.match(DECL, l) or l.strip() == '' or l.startswith('end ') or l.startswith('#')):
                    break
                if kind in ('theorem', 'lemma', 'instance'):
                    if ':=' in l:
                        out.append(l.split(':=')[0].rstrip())
                        break
                out.append(l)
            return i + 1, '\n'.join(out).rstrip()
    raise SystemExit(f'{name} not found in {path} at {PIN}')


# characters allowed inside listings: ASCII plus the literate table of preamble.tex
MISSING = set()
LIT = set('→←↔∀∃∧∨¬≤≥≠⟨⟩ℝℕℤ𝓝∈×⨅∑∫χρμλ½·⊗⊕₀−∘⊆∅′τεδζπ²𝟙≡⟺⇒∞çãáéíóúêõâ∉∣ℂ∏𝓞ω≃ₗᵢ𝔤ℚΞΔβ¹⁻ᶜ₁₂₃∩∪⊂≥₊ℙΣσΛαν–⁴↦')


def check(s):
    bad = sorted({c for c in s if ord(c) > 127 and c not in LIT})
    if bad:
        MISSING.update(bad)
    return s


def tex(s):
    m = {'\\': r'\textbackslash{}', '&': r'\&', '%': r'\%', '$': r'\$', '#': r'\#', '_': r'\_', '{': r'\{', '}': r'\}',
         '~': r'\textasciitilde{}', '^': r'\textasciicircum{}'}
    return ''.join(m.get(c, c) for c in s)


def D(name):
    return r'\D{' + name + '}'


def registry_state(e):
    """State of the link in the index, with the registry's view where it disagrees."""
    st, why, _ = estado_hoje.link_state(H, e)
    extra = ''
    if why:
        extra = '; registry ' + e['estado'] + '; at commit ' + SPIN + ' ' + why
    for oid, o in GS_STATE['obrigacoes'].items():
        for ev in o.get('evidencia_kernel', []):
            if ev.get('teorema') == e['nome'] and o['estado'] != st and o['estado'] == 'VERIFICATION_REQUIRED':
                extra = (r'; in \file{registro/GLOBAL_STATE.json} at this commit the obligation ' + oid +
                         r' is \st{VERIFICATION_REQUIRED}: the kernel accepted the proof on earlier sources, and files of its import closure ('
                         + ', '.join(r'\file{' + f + '}' for f in ev.get('fecho_alterado_ou_nao_auditado', [])) +
                         ') changed after the seal')
    return st, extra


def lemma(e, label=None):
    line, st = statement(e['arquivo'], e['nome'])
    state, extra = registry_state(e)
    path = e['arquivo'][len('atk-kernel/'):]
    head = (r'\noindent ' + (r'\textbf{' + label + '} ' if label else '') + D(e['nome']) + r' \quad[\st{' + state + '}' +
            extra + r']\\ {\small\F{' + path + '}:' + str(line) + r' @\,\texttt{' + PINFULL[:7] + '}}')
    return head + '\n' + r'\begin{lstlisting}[style=leanfull]' + '\n' + check(st) + '\n' + r'\end{lstlisting}'


def lemma_by_name(path, name, state_note):
    line, st = statement(path, name)
    p = path[len('atk-kernel/'):]
    return (r'\noindent ' + D(name) + r' \quad[' + state_note + r']\\ {\small\F{' + p + '}:' + str(line) +
            r' @\,\texttt{' + PINFULL[:7] + '}}\n' + r'\begin{lstlisting}[style=leanfull]' + '\n' + check(st) + '\n' + r'\end{lstlisting}')


IDEA = {
'RH': r"""The approach replaces the Riemann hypothesis by a statement about one decreasing sequence of
real numbers and then aims at a lower bound on how fast that sequence loses mass. By
\D{ATK.NecessidadeRH.rh_iff_DN} the hypothesis holds if and only if the B\'aez-Duarte distance
$D_N$ tends to $0$, and by \D{ATK.RiemannConcrete.DN_tendsto_iInf} $D_N$ always converges to
$D_\infty=\inf_N D_N$; so the target is the open step RH.4, $D_\infty=0$
(\D{ATK.ObligationChains.RH_DInf}), which implies the hypothesis by
\D{ATK.ObligationChains.rh_de_dinf}. The Gram--Schur identity \D{ATK.GramSchur.DN_telescopia} writes
$D_N=D_1-\sum_{k<N}u_k^2/s_k$ exactly, which turns the hypothesis into the convergence of one series
(\D{ATK.GramSchur.rh_iff_soma_schur}) and into the divergence of $\sum\log(D_n/D_{n+1})$
(\D{ATK.GramSchur.rh_iff_log_diverge}). The proposed closing mechanism is a lower bound on the
relative loss per block: \D{ATK.GramSchur.rh_de_minorante_blocos} proves that if
$D_{K(j+1)}\le(1-a_j)D_{K(j)}$ with $\sum_j a_j=\infty$, then the hypothesis holds. A second, independent
reformulation goes through total positivity: from Hadamard's genus-zero factorisation and Edrei's
theorem, \D{ATK.MapaLacunas.rh_iff_tn} identifies the hypothesis with RH.1, the total nonnegativity
of the Toeplitz matrix of the Taylor coefficients of $\Xi$, and \D{ATK.MapaLacunas.dinf_iff_tn}
links the two open steps. The direction RH $\Rightarrow$ TN (RH.2) is discharged. On the numerical
side, the registry records for the smoothed M\"obius coefficients $\mu(k)(1-\ln k/\ln N)$ a certified
$\|r_N\|^2$ of $0.0469\pm0.0002$ at $N=10^4$, still decreasing (instrument \texttt{I.suavizado}, state
\st{CONVERGING}); this is evidence outside the kernel and is not part of any proof.""",
'PNP': r"""The approach works over one concrete machine model and isolates a single lower bound.
\D{ATK.EnunciadosOficiais.pnp_iff_modelo} identifies the official statement with
$\mathrm{P}\neq\mathrm{NP}$ for \D{ATK.ModeloPNP.modeloPNP}. With the Cook--Levin theorem
(\D{ATK.CookLevinNP.cookLevin}) and $\mathrm{SAT}\in\mathrm{NP}$ (\D{ATK.SATemNP.sat_em_NP_modelo})
proved in the kernel, \D{ATK.Conditional.PvsNP.pneNP_iff_sat_not_in_P} reduces the target to
PNP.1, $\mathrm{SAT}\notin\mathrm{P}$ (\D{ATK.Conditional.PvsNP.SATNotInP}). A circuit route reduces
it further: \D{ATK.PemPpoly.p_ne_np_de_naoPpoly} derives $\mathrm{P}\neq\mathrm{NP}$ from the
statement that NP is not contained in $\mathrm{P}/\mathrm{poly}$, and Shannon's counting theorem
\D{ATK.Shannon.shannon} shows that, for $n\ge4$, some Boolean function on $n$ inputs has no circuit
of size $2^n/(8n)$. What the approach must supply is such hardness for a function in NP.
\D{ATK.FinalRoot.pnp_depende_do_modelo} records why the model matters: for the parametric
statement there are models in which $\mathrm{P}\neq\mathrm{NP}$ holds and models in which it fails.""",
'NS': r"""The target is statement (A) of the Clay description, identified with the model by
\D{ATK.EnunciadosOficiais.ns_iff_clay} and \D{ATK.LigacaoNS.clayA_iff}. The approach controls the
enstrophy $y(t)$. The blow-up criterion \D{ATK.NSCriterio.criterio} (Leray, field B3, NSCRITSTATE)
reduces global regularity to the a priori enstrophy bound NS.2
(\D{ATK.Conditional.NavierStokes.EnstrophyAPrioriBound}): the reduction is
\D{ATK.Conditional.NavierStokes.ns_conditional}, used by the route of the last subsection. For the model inequality
$y'\le-ay+by^3$ the kernel has the whole phase picture: below the exact point $by_0^2=a$ the solution
stays bounded (\D{ATK.UnifiedObligations.ns_regime_abaixo}, \D{ATK.ObligationChains.ns_dado_pequeno}),
at the exact point the constant is a solution (\D{ATK.UnifiedObligations.ns_ponto_exato}), and above
it the comparison equation blows up in finite time (\D{ATK.UnifiedObligations.ns_regime_acima}), at
Leray's rate (\D{ATK.NSExplosao.taxa_leray}). The differential inequality NS.1 therefore settles small
data but cannot settle large data by itself (the index marks it \emph{not sufficient}); the open content
is NS.2 for large data. \D{ATK.FinalRoot.ns_depende_do_modelo} shows that the parametric statement
holds in some models and fails in others, so the fidelity theorem \D{ATK.LigacaoNS.clayA_iff} is
essential.""",
'YM': r"""By the holder's decision of 22 December 2026 the target is the Osterwalder--Schrader form
\D{ATK.YMOS.YM_OS}: for every compact simple $G\subseteq U(N)$ and invariant probability measure, a
family of Schwinger functions that is a continuum limit of the Wilson lattice theory
(\D{ATK.YMOS.LimiteContinuo}), satisfies OS1--OS3, is non-Gaussian (\D{ATK.YMOS.NaoGaussiana}) and
has a Euclidean gap $\Delta>0$ (\D{ATK.YMOS.GapEuclidiano}). The approach builds that family step by
step: each condition is a separate open definition, so each can be attacked and checked alone. The
kernel has \D{ATK.YMOficial.clay_implica_nucleo} (the Clay statement implies the core statement) and
\D{ATK.YMOficial.trivial_nao_e_nao_trivial} (the trivial theory is not non-trivial), which rules out the
degenerate witness. The reconstruction bridge \D{ATK.ResiduoYM.OSConverse} connects the Euclidean and
the Wightman pictures. The model parameter (L5) is unresolved.""",
'BSD': r"""The approach takes the rank statement and the refined formula through equivalences proved in
the kernel under two hypotheses, modularity and Mordell--Weil: \D{ATK.LigacaoBSD.posto_iff} for the
rank part and \D{ATK.BSDRefinada.bsdFull_iff} for the full statement. The Mordell--Weil hypothesis has
a proof accepted by the kernel, \D{ATK.MordellWeilGeral.mordellWeil} (MWSTATE), so the
route reduces to
\D{ATK.ClosedMathRotas.rota_lacuna_bsd_sem_mw}, with thirteen fields instead of fourteen. Modularity
is a published theorem (Wiles, Taylor--Wiles, Breuil--Conrad--Diamond--Taylor) not yet formalised;
\D{ATK.IntegracaoFCBSDMW.hasseWeilQ_de_modularidade} reduces the Hasse--Weil property to it. The
Tamagawa factor is a finite product (\D{ATK.BSDRefinada.tamagawa_eq_prod}). What remains open is
BSD.1, the equality of rank and analytic rank when the analytic rank is at least 2
(\D{ATK.Conditional.BSD.RankOpen}), and the refined formula.""",
'Hodge': r"""The approach first makes the statement faithful, then attacks it. The Hodge model
\D{ATK.Conditional.Hodge.HodgeModel} (L3) is a parameter; the structure
\D{ATK.HodgeOficial.ConstrucoesHodge} lists what a genuine statement needs: the analytic space
$X(\mathbb C)$, the pure Hodge structure of weight $2p$ on $H^{2p}(X(\mathbb C),\mathbb Q)$ and the
cycle class map. \D{ATK.HodgeOficial.hodge_cl_zero_iff} shows that with a degenerate cycle class the
statement collapses to ``every Hodge class is $0$'', so these constructions must be the real ones. The
kernel has the first analytic pieces: $X(\mathbb C)$ is compact (\D{ATK.HodgeAnalitico.compactSpace_XC})
and $\mathbb P^N(\mathbb C)$ is a complex manifold (\D{ATK.HodgeCartas.isManifold_PN}).""",
'Beal': r"""The statement is $\Pi^0_1$ (\D{ATK.LogicaClassica.beal_pi01}), and a counterexample would be
certified by one finite box that fails a decidable check (\D{ATK.LogicaClassica.beal_falso_certificado}).
\D{ATK.UnifiedObligations.beal_iff_caixas} reduces the conjecture to all bounded boxes, and
\D{ATK.BealFermatDescent.beal_iff_residual_descida} to the exclusion of the residual of a descent. The
approach closes families of exponent triples one by one: \D{ATK.BealUniforme.sem_solucao_de_flt}
excludes solutions whenever Fermat's Last Theorem holds for an $n$ dividing all three exponents;
\D{ATK.BealUniforme.beal_familia} closes the families with $3\mid\gcd$ or $4\mid\gcd$;
\D{ATK.KummerBernoulli.bealFor_mdc_kummer} closes $p\mid\gcd$ for $p\in\{23,29,31\}$ given Kummer's
criterion (\st{PROOF_REQUIRED}); and \D{ATK.SubelosBeal.caixa_ate_dez} closes every box with variables
up to 10. The regular-prime family \D{ATK.SubelosBeal.bealFor_mdc_regular} is stated and not yet
proved. Fermat's Last Theorem enters as an external certificate.""",
}
KEY = {'RH': ['RH.c.DN', 'RH.c.DN_tendsto', 'RH.c.rh_de_dinf', 'RH.c.DN_telescopia', 'RH.c.soma_schur', 'RH.c.minorante_blocos', 'RH.c.rh_iff_tn', 'RH.c.dinf_iff_tn', 'RH.2'],
       'PNP': ['PNP.c.modelo', 'PNP.c.cook_levin', 'PNP.c.sat_em_NP', 'PNP.c.sat_not_in_P', 'PNP.c.ppoly', 'PNP.c.shannon', 'PNP.c.depende_modelo'],
       'NS': ['NS.c.clay', 'NS.c.clayA', 'NS.c.criterio', 'NS.c.dado_pequeno', 'NS.c.ponto_exato', 'NS.c.regime_acima', 'NS.c.taxa_leray', 'NS.c.depende_modelo'],
       'YM': ['YM.c.clay_nucleo', 'YM.c.trivial'],
       'BSD': ['BSD.c.posto', 'BSD.c.full', 'BSD.c.mordell_weil', 'BSD.c.hasse_weil_mod', 'BSD.c.tamagawa'],
       'Hodge': ['Hodge.c.cl_zero', 'Hodge.c.XC_compacto', 'Hodge.c.PN_variedade'],
       'Beal': ['Beal.c.pi01', 'Beal.c.falso_certificado', 'Beal.c.caixas', 'Beal.c.descida', 'Beal.c.flt', 'Beal.c.familia', 'Beal.c.kummer', 'w_Beal.F2.1']}
LINE = {'RH': 'RH', 'PNP': 'PNP', 'NS': 'NS', 'YM': 'YM', 'BSD': 'BSD', 'Hodge': 'Hodge', 'Beal': 'Beal'}
SLUG = {'RH': 'rh', 'PNP': 'pnp', 'NS': 'ns', 'YM': 'ym', 'BSD': 'bsd', 'Hodge': 'hodge', 'Beal': 'beal'}
OPEN = ('OPEN_MATH', 'PROOF_REQUIRED', 'PARAMETER_UNRESOLVED', 'WITNESS_REQUIRED')
ROTAS = 'atk-kernel/ATK/ClosedMathRotas.lean'
ROTA_NAME = {'RH': 'rota_lacuna_rh', 'Beal': 'rota_lacuna_beal', 'NS': 'rota_lacuna_ns', 'PNP': 'rota_lacuna_pnp',
             'BSD': 'rota_lacuna_bsd_sem_mw', 'Hodge': 'rota_lacuna_hodge', 'YM': 'rota_lacuna_ym'}
ROTAS_LOG = subprocess.run(['git', '-C', ROOT, 'log', '-1', '--format=%h', PIN, '--', ROTAS], capture_output=True, text=True).stdout.strip()


def section2(p):
    o = []
    o.append(r'\authorbox{\textbf{Draft for the author\textquotesingle s review.} This section was written from the'
             r' repository at commit \texttt{' + PINFULL[:7] + r'}: the route of the index \file{atk-kernel/FINAL_ROOT/FINAL_ROOT.json},'
             r' the Lean statements at that commit, the registry \file{registro/GLOBAL_STATE.json} and the reverse oracle'
             r' \file{registro/ORACULO_REVERSO.json} (protocol \file{BACKWARD_ORACLE_PROTOCOL.md}). Every Lean statement'
             r' below is copied from the source; every state is the registry\textquotesingle s' + (r', updated to commit \texttt{' + SPIN + r'} by the statement map \file{papers/mapa-enunciados}' if H else '') + r'. It describes the proposed'
             r' approach; it does not claim that the open steps are proved.}')
    o.append(r'\subsection{Idea of the approach}')
    o.append(IDEA[p])
    o.append(r'\subsection{Key lemmas}')
    o.append(r'Each statement is copied from the Lean source at commit \texttt{' + PINFULL[:7] + r'}; the state in brackets is the registry\textquotesingle s' + (r' as of commit \texttt{' + SPIN + '}' if H else '') + '.')
    for i in KEY[p]:
        o.append(lemma(BY[i]))
    o.append(r'\subsection{Reading in the convergent and FDE layers}')
    if p in ('RH', 'Beal'):
        o.append(r'The coexistence layer has an inhabitant for this line: \D{ATK.FDEClosure.closedFDE_RH_Beal} is a term of'
                 r' \D{ATK.FDEClosure.CLOSED_FDE} on the lines RH and Beal (state \st{CLOSED_FDE}). It records that the'
                 r' convergent reading of this route is consistent and non-trivial; it is not a classical closure.')
        o.append(lemma(BY['G.FDE_RH_Beal']))
    else:
        o.append(r'The coexistence layer has no inhabitant recorded for this line at this commit.')
    ins = [i for i in FR.get('instrumentos', []) if i.get('problema') == p]
    if ins:
        o.append(r'Numerical instruments recorded for this line (outside the kernel): ' +
                 '; '.join(r'\texttt{' + tex(i['id']) + r'} (\st{' + i['estado'] + r'}, \F{' + i.get('caminho', '') + '})' for i in ins) + '.')
    o.append(r'In the kernel these layers never decide a classical statement: \D{ATK.FDEClosure.closed_fde_nao_decide}'
             r' gives \D{ATK.FDEClosure.CLOSED_FDE} inhabitants for a specification and for its negation, and'
             r' \D{ATK.ConvergenceLedger.converging_never_closes} shows that a converging record never reaches'
             r' \st{CLOSED_MATH} or \st{VERIFIED}.')
    o.append(lemma(BY['G.fde_nao_decide']))
    o.append(lemma(BY['G.convergente_nao_fecha']))
    o.append(r'\subsection{How the open steps would close}')
    o.append(r'For each open step, the exact type that a kernel-accepted term must have, and the kernel-accepted'
             r' reductions that would turn such a term into the target.')
    opens = [e for e in FR['elos'] if e['problema'] == p and e['estado'] in OPEN and e['papel'] != 'terminal']
    for e in opens:
        o.append(r'\paragraph{' + tex(e['id']) + '}')
        o.append(lemma(e))
        cons = [c for c in FR['elos'] if e['id'] in c.get('depende', []) and c['estado'] in ('VERIFIED', 'CLOSED_MATH')]
        if cons:
            o.append(r'Consumed by: ' + ', '.join(D(c['nome']) + r' (\st{' + estado_hoje.link_state(H, c)[0] + '})' for c in cons) + '.')
            for c in cons:
                o.append(lemma(c))
        else:
            o.append(r'No kernel-accepted reduction in the index consumes this step yet.')
    fields = [c for c in OR['campos'] if c['entrada']['linha'] == LINE[p]]
    if fields:
        o.append(r'\paragraph{Fields of \texttt{ClosedMathReal.Lacunas} for this line (reverse oracle)}')
        o.append(r'\begin{itemize}\small')
        for c in fields:
            s = c['saida']
            obl = c['entrada']['obrigacao']
            st = GS_STATE['obrigacoes'].get(obl if obl != 'O1' else 'O1m', {}).get('estado', c['estado'])
            eq = s['equivalente_ao_enunciado']
            o.append(r'\item ' + obl + r': exact type \texttt{' + tex(s['tipo_exato']) + r'}; consumed by ' + D(s['consumido_por']) +
                     '; ' + ('equivalent to the official statement by ' + D(eq) if eq.startswith('ATK.') else 'equivalence with the official statement not shown') +
                     '; ' + ('discharged by ' + D(s['descarregado_por']) if s['descarregado_por'].startswith('ATK.') else 'no accepted file discharges it') +
                     r'; registry state \st{' + st + '}.')
        o.append(r'\end{itemize}')
        rst = estado_hoje.decl_state(H, 'ATK.ClosedMathRotas.' + ROTA_NAME[p], 'VERIFICATION_REQUIRED')
        if rst == 'VERIFIED':
            o.append(r'The route for this line in \file{atk-kernel/ATK/ClosedMathRotas.lean} (last change \texttt{' + ROTAS_LOG +
                     r'}; at commit \texttt{' + SPIN + r'} it is in the whole-library axiom audit with the standard axioms, so its state is \st{VERIFIED}):')
        else:
            o.append(r'The route for this line in \file{atk-kernel/ATK/ClosedMathRotas.lean} (last change \texttt{' + ROTAS_LOG +
                     r'}; recorded in the registry as not yet compiled, so its state is \st{VERIFICATION_REQUIRED}):')
        o.append(lemma_by_name(ROTAS, 'ATK.ClosedMathRotas.' + ROTA_NAME[p], r'\st{' + rst + '}'))
    return '\n\n'.join(o)


MW_NOTE = (r'registry state \st{CLOSED_MATH} at commit \texttt{' + SPIN + r'}, after the audit of its import closure'
           if GS_STATE['obrigacoes'].get('MW', {}).get('estado') == 'CLOSED_MATH' else
           'at this commit the registry asks for a new compilation, because files of its import closure changed after the seal')
IDEA['BSD'] = IDEA['BSD'].replace('MWSTATE', MW_NOTE)
_nsst = estado_hoje.decl_state(H, 'ATK.NSCriterio.criterio', 'VERIFIED')
IDEA['NS'] = IDEA['NS'].replace('NSCRITSTATE', r'\st{' + _nsst + '}' + ('' if _nsst == 'VERIFIED' else
    r'; registry \st{VERIFIED}; at commit \texttt{' + SPIN + r'} ' + estado_hoje.reason(H['decl']['ATK.NSCriterio.criterio'][1], 'en')))


for p in SLUG:
    with open(os.path.join(OUT, SLUG[p] + '-sec2-en.tex'), 'w') as f:
        f.write('% generated by gen_secao2.py from ' + PINFULL + ' -- the prose of 2.1 lives in gen_secao2.py\n' + section2(p) + '\n')
if MISSING:
    raise SystemExit('unmapped characters in Lean statements: ' + ''.join(sorted(MISSING)))
print('ok', PINFULL)
