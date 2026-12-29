#!/usr/bin/env python3
"""Generate the route/status sections of the seven solution articles (English) and of the
book chapters (Portuguese) from pinned registry files.

All inputs are read with `git show PIN:path`, so the output depends only on the pinned commits:
  - atk-kernel/FINAL_ROOT/FINAL_ROOT.json   (links, states, open steps)
  - registro/GLOBAL_STATE.json              (gates, ClosedMathReal fields, summary)
  - registro/KERNEL_DELTA.json              (gate checkpoint per module)
  - Lean sources, to locate each declaration at the pinned commit
and, optionally, the README of a local clone of ShantiDraconis/mvei-formal-public.

Usage: python3 gen_solucoes.py PIN [MVEI_DIR]
"""
import json, re, subprocess, sys, hashlib, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import estado_hoje

PIN = sys.argv[1]
MVEI = sys.argv[2] if len(sys.argv) > 2 else None
ROOT = subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True).stdout.strip()
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gerado')
BOOK = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '04-livro', 'gerado')
REPO = 'https://github.com/ShantiDraconis/M-Core'


def show(path, rev=PIN, binary=False):
    r = subprocess.run(['git', '-C', ROOT, 'show', f'{rev}:{path}'], capture_output=True)
    if r.returncode != 0:
        return None
    return r.stdout if binary else r.stdout.decode('utf-8', 'replace')


PINFULL = subprocess.run(['git', '-C', ROOT, 'rev-parse', PIN], capture_output=True, text=True).stdout.strip()
FR = json.loads(show('atk-kernel/FINAL_ROOT/FINAL_ROOT.json'))
GS = json.loads(show('registro/GLOBAL_STATE.json'))
KD = json.loads(show('registro/KERNEL_DELTA.json'))
H = estado_hoje.load(ROOT)
GS_STATE = H['gs'] if H else GS  # obligation and Lacunas states (today's when the overlay is on)
FRBLOB = subprocess.run(['git', '-C', ROOT, 'rev-parse', f'{PIN}:atk-kernel/FINAL_ROOT/FINAL_ROOT.json'],
                        capture_output=True, text=True).stdout.strip()

# ---------------------------------------------------------------- LaTeX helpers
UMAP = {'¬': r'$\neg$', '±': r'$\pm$', '²': r'$^2$', '·': r'$\cdot$', 'Δ': r'$\Delta$', 'Λ': r'$\Lambda$',
        'Ξ': r'$\Xi$', 'Π': r'$\Pi$', 'Σ': r'$\Sigma$', 'ε': r'$\varepsilon$', 'ζ': r'$\zeta$',
        'λ': r'$\lambda$', 'μ': r'$\mu$', 'ν': r'$\nu$', 'σ': r'$\sigma$', 'ᴺ': r'$^N$', 'ᵢ': r'$_i$',
        '–': '--', '—': '---', '‖': r'$\|$', '…': r'\dots{}', '⁰': r'$^0$', '⁴': r'$^4$', '⁺': r'$^+$',
        '⁻': r'$^-$', '₀': r'$_0$', '₁': r'$_1$', '₂': r'$_2$', '₃': r'$_3$', '₅': r'$_5$', 'ₙ': r'$_n$',
        'ℂ': r'$\mathbb{C}$', 'ℙ': r'$\mathbb{P}$', 'ℚ': r'$\mathbb{Q}$', '→': r'$\to$',
        '↔': r'$\leftrightarrow$', '⇒': r'$\Rightarrow$', '∃': r'$\exists$', '∈': r'$\in$',
        '∏': r'$\prod$', '−': r'$-$', '√': r'$\surd$', '∞': r'$\infty$', '∣': r'$\mid$',
        '∤': r'$\nmid$', '≈': r'$\approx$', '≠': r'$\neq$', '≤': r'$\le$', '≥': r'$\ge$',
        '⊕': r'$\oplus$', '⟺': r'$\iff$', '’': "'", '“': '``', '”': "''"}


def tex(s):
    s = s or ''
    out = []
    for ch in s:
        if ch in '\\':
            out.append(r'\textbackslash{}')
        elif ch in '&%$#_{}':
            out.append('\\' + ch)
        elif ch == '~':
            out.append(r'\textasciitilde{}')
        elif ch == '^':
            out.append(r'\textasciicircum{}')
        elif ord(ch) > 127 and ch in UMAP:
            out.append(UMAP[ch])
        elif ord(ch) > 0x24F:
            raise SystemExit(f'unmapped character {ch!r} in {s!r}')
        else:
            out.append(ch)
    return ''.join(out)


def D(name):
    # \D is a url command (breaks at . and _): only characters that url accepts
    if re.search(r'[{}%#\\]', name):
        return r'\texttt{' + tex(name) + '}'
    return r'\D{' + name + '}'


# ---------------------------------------------------------------- locating declarations
DECL = r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class|axiom|instance|opaque)\s+'
_src = {}


def source(path, rev):
    k = (path, rev)
    if k not in _src:
        _src[k] = show(path, rev)
    return _src[k]


def locate(e):
    """Return (commit, line) where the declaration is found, trying PIN then the link's own commit."""
    path, name = e.get('arquivo'), e['nome']
    if not path:
        return None, None
    parts = name.split('.')
    tails = ['.'.join(parts[i:]) for i in range(len(parts))]
    for rev in (PINFULL, e.get('commit') or FR['commit_fontes']):
        src = source(path, rev)
        if src is None:
            continue
        lines = src.split('\n')
        for t in reversed(tails):  # shortest suffix last: prefer the longest unambiguous match
            pat = re.compile(DECL + re.escape(t) + r'(?![\w.\'])')
            hits = [i + 1 for i, l in enumerate(lines) if pat.search(l)]
            if len(hits) == 1:
                return rev, hits[0]
        t = parts[-1]
        pat = re.compile(DECL + re.escape(t) + r'(?![\w.\'])')
        hits = [i + 1 for i, l in enumerate(lines) if pat.search(l)]
        if hits:
            return rev, hits[0]
        # declarations produced by a command (e.g. `compor_incond ORIG com ...`): the line that names
        # the original declaration, i.e. the name without its first namespace component after ATK.
        if len(parts) > 3:
            orig = '.'.join([parts[0]] + parts[2:])
            hits = [i + 1 for i, l in enumerate(lines) if orig in l and not l.lstrip().startswith('#print')]
            if hits:
                return rev, hits[0]
    return None, None


def module_of(e):
    if e.get('modulo'):
        return e['modulo']
    p = e.get('arquivo') or ''
    m = re.match(r'atk-kernel/(.*)\.lean$', p)
    return m.group(1).replace('/', '.') if m else None


def checkpoint(e):
    mod = module_of(e)
    rec = KD['modulos'].get(mod) if mod else None
    if not rec or not rec.get('historico'):
        return None
    last = rec['historico'][-1]
    src = show(e['arquivo'], PINFULL, binary=True)
    same = src is not None and hashlib.sha256(src).hexdigest() == last.get('sha256')
    return {'estado': last.get('estado'), 'commit': (last.get('commit_fonte') or '')[:7],
            'implantacao': (last.get('implantacao') or '')[:8], 'igual': same}


# ---------------------------------------------------------------- vocabulary
PROB = ['RH', 'PNP', 'NS', 'YM', 'BSD', 'Hodge', 'Beal']
SLUG = {'RH': 'rh', 'PNP': 'pnp', 'NS': 'ns', 'YM': 'ym', 'BSD': 'bsd', 'Hodge': 'hodge', 'Beal': 'beal'}
NAME_EN = {'RH': 'The Riemann hypothesis', 'PNP': 'P versus NP', 'NS': 'Navier--Stokes regularity',
           'YM': 'Yang--Mills existence and mass gap', 'BSD': 'The Birch and Swinnerton-Dyer conjecture',
           'Hodge': 'The Hodge conjecture', 'Beal': 'The Beal conjecture'}
ROLE = {'en': {'definicao': 'definition', 'equivalencia': 'equivalence', 'reducao': 'reduction', 'prova': 'proof',
               'descarga': 'discharge', 'habitante': 'inhabitant', 'criterio_refutacao': 'refutation criterion',
               'elo_aberto': 'open step', 'refutacao': 'refutation', 'terminal': 'target'},
        'pt': {'definicao': 'definição', 'equivalencia': 'equivalência', 'reducao': 'redução', 'prova': 'prova',
               'descarga': 'descarga', 'habitante': 'habitante', 'criterio_refutacao': 'critério de refutação',
               'elo_aberto': 'passo aberto', 'refutacao': 'refutação', 'terminal': 'alvo'}}
REL = {'en': {'EQUIVALENTE': 'equivalent to the target', 'MAIS_FORTE_OU_IGUAL': 'sufficient (stronger or equal)',
              'MAIS_FRACO_OU_IGUAL': 'necessary (weaker or equal)', 'NAO_SUFICIENTE': 'not sufficient',
              'NAO_AVALIADO': 'not evaluated', 'NAO_APLICAVEL': ''},
       'pt': {'EQUIVALENTE': 'equivalente ao alvo', 'MAIS_FORTE_OU_IGUAL': 'suficiente (mais forte ou igual)',
              'MAIS_FRACO_OU_IGUAL': 'necessário (mais fraco ou igual)', 'NAO_SUFICIENTE': 'não suficiente',
              'NAO_AVALIADO': 'não avaliado', 'NAO_APLICAVEL': ''}}

# English glosses of the open, refuted and external links (the registry notes are in Portuguese).
GLOSS = {
    'RH.1': 'total positivity of the Toeplitz matrix of the Taylor coefficients of $\\Xi$',
    'RH.3': '$cD_3\\ge0$ on every window (implied by RH)', 'RH.3k': 'order-$k$ window conditions (implied by RH)',
    'RH.4': '$D_\\infty=0$', 'RH.ULB': 'uniform logarithmic bound (target: $\\Lambda_N=\\ln N\\cdot W_N$ bounded)',
    'RH.c.pi01': 'RH as a $\\Pi^0_1$ sentence in the kernel (Davis--Matiyasevich--Robinson in the literature)',
    'RH.r.rh2_sem_genero': 'the RH.2 link without the genus hypothesis is false',
    'RH.r.rh4_finito': 'a finite version of RH.4 is false', 'RH.r.cd3_insuficiente': '$cD_3\\ge0$ does not imply RH',
    'RH.r.logconcavidade': 'strict log-concavity of order three is not sufficient',
    'RH.r.logDerivPositivity': 'the log-derivative positivity hypothesis is refuted',
    'RH.r.potencia': 'power decay of $D_N$ is refuted', 'RH.r.uniforme': 'the uniform variant is refuted',
    'RH.r.contracao': 'the contraction route is closed (refuted)',
    'w_RH.F8.2': '$\\Lambda_n\\ge\\lambda>0$ (polynomial decay) refuted under Burnol\'s lower bound',
    'PNP.1': '$\\mathrm{SAT}\\notin\\mathrm{P}$ over the Mathlib machine model (equivalent via Cook--Levin)',
    'NS.1': 'differential inequality for the enstrophy; closes for small data, the comparison fails for large data',
    'NS.2': 'a priori enstrophy bound for large data (O3)',
    'YM.0': 'the Yang--Mills model parameter (L5): no genuine model in Mathlib',
    'YM.OS0': 'continuum limit of the Wilson lattice theory', 'YM.OS1': 'Osterwalder--Schrader axiom OS1',
    'YM.OS2': 'Osterwalder--Schrader axiom OS2', 'YM.OS3': 'Osterwalder--Schrader axiom OS3',
    'YM.NG': 'non-Gaussianity of the limit', 'YM.gap': 'Euclidean mass gap $\\Delta>0$',
    'YM.ponte': 'reconstruction bridge OS $\\to$ Wightman',
    'BSD.1': 'rank part and refined formula (RankOpen / RefinedOpen)',
    'Hodge.0': 'the Hodge model parameter (L3): no genuine model in Mathlib',
    'Hodge.C': 'constructions missing from Mathlib: scheme/ideal bridge, $X(\\mathbb{C})$ as complex submanifold, de Rham, cycle class',
    'Beal.1': 'all exponent boxes', 'w_Beal.F1.2': 'case $p\\mid\\gcd(x,y,z)$ for every odd regular prime $p$',
    'Beal.ext.FLT': 'Fermat\'s Last Theorem, used as an external certificate (registry decision of 23/12/2026); not re-checked here',
    'G.CLASSICO': 'the classical closure of the seven targets: none constructed',
}
FALTA_EN = {
    'RH': 'A proof of \\texttt{RiemannHypothesis} or a zero off the critical line. The open links are RH.1, RH.4 and RH.ULB.',
    'PNP': 'A separation of the classes P and NP of the model, or their equality (link PNP.1).',
    'NS': 'Statement (A) of the Clay description; its negation is (C); the periodic statements (B), (D) are outside this target (links NS.1, NS.2).',
    'YM': 'In the Osterwalder--Schrader form: continuum limit of the Wilson theory, OS0--OS3, non-Gaussianity, Euclidean gap $\\Delta>0$, and the bridge OS $\\to$ Wightman.',
    'BSD': 'The rank statement of the Clay description and the refined formula (link BSD.1).',
    'Hodge': 'The statement itself is not yet faithful: Mathlib lacks $X(\\mathbb{C})$ as a complex submanifold, de Rham cohomology with its Hodge decomposition, and the cycle class map.',
    'Beal': 'The remaining exponent triples, or a counterexample (link Beal.1). The uniform law covers $3\\mid\\gcd$ and $4\\mid\\gcd$ of the exponents, and the box of variables up to 10 is closed.',
}
MVEI_MAP = {'RH': ['millennium-riemann-I', 'riemann-offcritical-zero-certifier'],
            'PNP': ['millennium-p-vs-np-classical', 'millennium-p-vs-np-I'],
            'NS': ['millennium-navier-stokes-I'],
            'YM': ['millennium-yang-mills', '-millennium-bsd-hodge-yangmills-I'],
            'BSD': ['millennium-birch-swinnerton-dyer-classical', 'millennium-bsd', '-millennium-bsd-hodge-yangmills-I'],
            'Hodge': ['millennium-hodge-classical', 'millennium-hodge', '-millennium-bsd-hodge-yangmills-I'],
            'Beal': []}
GENERAL_MVEI = ['Millennium', 'axiomatic-millenium', 'Millenium--core']


def mvei_rows():
    if not MVEI:
        return {}, None
    txt = open(os.path.join(MVEI, 'README.md'), encoding='utf-8').read()
    commit = subprocess.run(['git', '-C', MVEI, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip()
    rows = {}
    for l in txt.split('\n'):
        m = re.match(r'\| \[`([^`]+)`\]\([^)]*\) \| `([0-9a-f]+)` \(([\d-]+)\) \|([^|]*)\|([^|]*)\|([^|]*)\|([^|]*)\|([^|]*)\|([^|]*)\|', l)
        if m:
            g = [x.strip().replace('\u202f', '').replace(' ', '') for x in m.groups()]
            rows[g[0]] = {'commit': g[1], 'data': g[2], 'fechados': g[4], 'condicionais': g[7], 'abertos': g[8]}
    return rows, commit


MV, MVCOMMIT = mvei_rows()

# ---------------------------------------------------------------- per-problem data
ELOS = FR['elos']
BYID = {e['id']: e for e in ELOS}
TERM = {o['nome'][2:]: o for o in FR['obrigacoes_terminais']}
LINES = GS['linhas']
OKSTATES = ('VERIFIED', 'CLOSED_MATH', 'CLOSED_FDE')
OPENSTATES = ('OPEN_MATH', 'PROOF_REQUIRED', 'PARAMETER_UNRESOLVED', 'WITNESS_REQUIRED', 'VERIFICATION_REQUIRED')
LOC = {}
for e in ELOS:
    LOC[e['id']] = locate(e)


def where(e, lang):
    if (e.get('arquivo') or '').startswith('atk-kernel/Mathlib/'):
        return r'Mathlib \texttt{' + FR['mathlib'][:7] + r'}: \F{' + e['arquivo'][len('atk-kernel/'):] + '}'
    rev, line = LOC[e['id']]
    if not rev:
        return r'\textit{' + ('not located' if lang == 'en' else 'não localizado') + '}'
    path = e['arquivo'][len('atk-kernel/'):] if e['arquivo'].startswith('atk-kernel/') else e['arquivo']
    return r'\F{' + path + '}:' + str(line) + r' @\,\texttt{' + rev[:7] + '}'


def cp(e, lang):
    c = checkpoint(e)
    if not c:
        return '---'
    ref = c['implantacao'] or c['commit']
    s = tex(c['estado']) + (r' \texttt{' + ref + '}' if ref else '')
    if not c['igual']:
        s += ' (' + ('source changed since' if lang == 'en' else 'fonte mudou depois') + ')'
    return s


def stale(e):
    """Obligation of the registry whose kernel evidence is this declaration and is now VERIFICATION_REQUIRED."""
    for oid, o in GS_STATE['obrigacoes'].items():
        for ev in o.get('evidencia_kernel', []):
            if ev.get('teorema') == e['nome'] and o['estado'] == 'VERIFICATION_REQUIRED' and e['estado'] != 'VERIFICATION_REQUIRED':
                return oid, ev.get('fecho_alterado_ou_nao_auditado', [])
    return None


def table(rows, lang, note=True):
    hdr = {'en': ['Link', 'Lean declaration', 'Role', 'State', 'Location (file:line @ commit)', 'Gate checkpoint'],
           'pt': ['Elo', 'Declaração Lean', 'Papel', 'Estado', 'Local (arquivo:linha @ commit)', 'Checkpoint do gate']}[lang]
    out = [r'{\footnotesize', r'\setlength{\tabcolsep}{3pt}\begin{longtable}{@{}' + ''.join(r'>{\raggedright\arraybackslash}p{%s\linewidth}' % w for w in ('0.11', '0.25', '0.11', '0.12', '0.22', '0.12')) + '@{}}',
           r'\toprule', ' & '.join(r'\textbf{' + h + '}' for h in hdr) + r'\\\midrule\endhead']
    for e in rows:
        n = ''
        if note:
            if lang == 'en':
                g = GLOSS.get(e['id'])
                rel = REL['en'].get(e.get('relacao'), '')
                n = '; '.join(x for x in [g, rel] if x)
            else:
                rel = REL['pt'].get(e.get('relacao'), '')
                n = '; '.join(x for x in [tex(e.get('nota') or ''), rel] if x)
        est, why_en, why_pt = estado_hoje.link_state(H, e)
        stv = r'\textsf{\scriptsize ' + est.replace('_', r'\_\allowbreak{}') + '}'
        if why_en:
            msg = {'en': 'registry: ' + e['estado'] + '; at commit ' + H['commit'][:7] + ' ' + why_en,
                   'pt': 'registro: ' + e['estado'] + '; no commit ' + H['commit'][:7] + ', ' + why_pt}[lang]
            n = '; '.join(x for x in [n, tex(msg)] if x)
        line = ' & '.join([D(e['id']), D(e['nome']), ROLE[lang].get(e['papel'], tex(e['papel'])),
                           stv, where(e, lang), r'{\scriptsize ' + cp(e, lang) + '}']) + r'\\'
        out.append(line)
        st_ = stale(e)
        if st_:
            msg = {'en': 'registry at this commit: obligation %s is VERIFICATION_REQUIRED, the import closure changed after the seal (%s)',
                   'pt': 'registro neste commit: a obrigação %s está em VERIFICATION_REQUIRED, o fecho de imports mudou depois do selo (%s)'}[lang]
            n = '; '.join(x for x in [n, tex(msg % (st_[0], ', '.join(st_[1])))] if x)
        if n:
            out.append(r'\multicolumn{6}{@{}p{0.98\linewidth}@{}}{\quad\textit{' + n + r'}}\\')
    out += [r'\bottomrule', r'\end{longtable}}']
    return '\n'.join(out)


def section(p, lang):
    es = [e for e in ELOS if e['problema'] == p]
    term = next(e for e in es if e['papel'] == 'terminal')
    ok = [e for e in es if e['estado'] in OKSTATES]
    opn = [e for e in es if e['estado'] in OPENSTATES and e['papel'] != 'terminal']
    ref = [e for e in es if e['estado'] == 'REFUTED']
    ext = [e for e in es if e['estado'] == 'VERIFIED_EXTERNAL']
    L = LINES.get(p, {})
    gate = L.get('portao', {}); gref = L.get('portao_refutacao', {})
    o = []
    T = (lambda en, pt: en if lang == 'en' else pt)
    o.append(r'\subsection*{' + T('Target and gates', 'Alvo e portões') + '}')
    o.append(T('The target is ', 'O alvo é ') + D(term['nome']) + ' (' + where(term, lang) + '), ' +
             T('registry state', 'estado no registro') + r' \st{' + term['estado'] + '}. ')
    if gate:
        o.append(T('Proof gate: ', 'Portão de prova: ') + r'\F{' + gate.get('arquivo', '') + '}' +
                 (T(' (present in main)', ' (existe no main)') if gate.get('existe_no_main') else T(' (not yet in main)', ' (ainda não existe no main)')) + '. ')
    if gref:
        o.append(T('Refutation gate: ', 'Portão de refutação: ') + r'\F{' + gref.get('arquivo', '') + '}, ' +
                 T('statement ', 'enunciado ') + r'\texttt{' + tex(gref.get('enunciado', '')) + '}.')
    o.append('')
    o.append(r'\subsection*{' + T('What the kernel has accepted on this route', 'O que o kernel já aceitou nesta rota') + '}')
    o.append(T('Equivalences, reductions, proofs and discharges in the registry with state ',
               'Equivalências, reduções, provas e descargas no registro com estado ') +
             r'\st{VERIFIED} ' + T('or', 'ou') + r' \st{CLOSED_MATH} (' + str(len(ok)) + ').')
    o.append(table(ok, lang, note=(lang == 'pt')))
    o.append(r'\subsection*{' + T('Steps of the route not yet certified', 'Passos da rota ainda sem certificado') + '}')
    falta = FALTA_EN[p] if lang == 'en' else tex('; '.join(TERM.get(p, {}).get('falta', [])))
    o.append(T('What the registry lists as missing for the target: ', 'O que o registro dá como faltando para o alvo: ') + falta)
    o.append(table(opn, lang))
    if ext:
        o.append(r'\subsection*{' + T('External certificates', 'Certificados externos') + '}')
        o.append(T('Used by the route but not checked by this kernel; this text has not re-checked them.',
                   'Usados pela rota, mas não conferidos por este kernel; este texto não os reconferiu.'))
        o.append(table(ext, lang))
    if ref:
        o.append(r'\subsection*{' + T('Variants refuted in the kernel', 'Variantes refutadas no kernel') + '}')
        o.append(T('Each line is a kernel-checked refutation of a candidate step; these routes are closed.',
                   'Cada linha é uma refutação, verificada pelo kernel, de um passo candidato; essas rotas estão fechadas.'))
        o.append(table(ref, lang))
    ins = [i for i in FR.get('instrumentos', []) if i.get('problema') == p]
    if ins:
        o.append(r'\subsection*{' + T('Numerical instruments (outside the kernel)', 'Instrumentos numéricos (fora do kernel)') + '}')
        o.append(r'\begin{itemize}\small')
        for i in ins:
            o.append(r'\item \texttt{' + tex(i['id']) + r'} \st{' + i['estado'] + '}: ' + r'\F{' + i.get('caminho', '') + '}' +
                     ('' if lang == 'en' else '. ' + tex(i.get('nota', ''))))
        o.append(r'\end{itemize}')
    reps = [r for r in MVEI_MAP[p] if r in MV]
    o.append(r'\subsection*{' + T('Related repositories', 'Repositórios relacionados') + '}')
    if reps:
        o.append(T('Kernel results per repository from ', 'Resultados de kernel por repositório, de ') +
                 r'\texttt{ShantiDraconis/mvei-formal-public} @\,\texttt{' + MVCOMMIT[:7] + '}. ' +
                 T('``Closed\'\' means the kernel accepted the statement as written in that file with the standard axioms; it is not a claim about the open problem.',
                   '``Fechado\'\' quer dizer que o kernel aceitou o enunciado como escrito naquele arquivo, com os axiomas padrão; não é afirmação sobre o problema aberto.'))
        o.append(r'\begin{center}\small\begin{tabular}{@{}llrrr@{}}\toprule')
        o.append(T(r'Repository & Source commit & Closed & Conditional & Open\\\midrule',
                   r'Repositório & Commit de origem & Fechados & Condicionais & Abertos\\\midrule'))
        for r in reps:
            m = MV[r]
            o.append(r'\texttt{' + tex(r) + r'} & \texttt{' + m['commit'] + '} (' + m['data'] + ') & ' + m['fechados'] + ' & ' + m['condicionais'] + ' & ' + m['abertos'] + r'\\')
        o.append(r'\bottomrule\end{tabular}\end{center}')
    else:
        o.append(T('No separate repository; the route lives in M-Core.', 'Sem repositório separado; a rota está no M-Core.'))
    return '\n'.join(o)


def status_counts():
    s = GS['resumo']
    return s


def main():
    os.makedirs(OUT, exist_ok=True)
    cnt = dict(FR['contagem_por_estado'])
    if H:
        cnt = {k: 0 for k in cnt}
        for e in ELOS:
            st_ = estado_hoje.link_state(H, e)[0]
            cnt[st_] = cnt.get(st_, 0) + 1
    lac = GS_STATE['lacunas_ClosedMathReal']
    lac_open = [x for x in lac if x['estado'] not in ('VERIFIED', 'CLOSED_MATH')]  # open or pending re-verification
    prov = {
        'pin': PINFULL, 'final_root_blob': FRBLOB, 'commit_fontes': FR['commit_fontes'],
        'final_root_classical': FR['final_root_classical'], 'contagem_por_estado': cnt,
        'lacunas_total': len(lac), 'lacunas_abertas': len(lac_open), 'mvei_commit': MVCOMMIT,
        'estados_de': H['commit'] if H else PINFULL, 'mapa_de_estados': 'papers/mapa-enunciados/MAPA_ENUNCIADOS.json' if H else None,
    }
    with open(os.path.join(OUT, 'proveniencia.json'), 'w') as f:
        json.dump(prov, f, indent=1, ensure_ascii=False)
    with open(os.path.join(OUT, 'proveniencia.tex'), 'w') as f:
        f.write('\\newcommand{\\solpin}{' + PINFULL[:7] + '}\n')
        f.write('\\newcommand{\\solpinfull}{' + PINFULL + '}\n')
        f.write('\\newcommand{\\solfrblob}{' + FRBLOB[:10] + '}\n')
        f.write('\\newcommand{\\solfontes}{' + FR['commit_fontes'][:7] + '}\n')
        f.write('\\newcommand{\\solclassico}{' + FR['final_root_classical'] + '}\n')
        f.write('\\newcommand{\\sollacunas}{' + str(len(lac_open)) + '}\n')
        f.write('\\newcommand{\\sollacunastotal}{' + str(len(lac)) + '}\n')
        f.write('\\newcommand{\\solmvei}{' + (MVCOMMIT or '')[:7] + '}\n')
        f.write('\\newcommand{\\solestadopin}{' + (H['commit'] if H else PINFULL)[:7] + '}\n')
        for k, v in cnt.items():
            f.write('\\newcommand{\\solcnt' + re.sub(r'[^A-Za-z]', '', k.title()) + '}{' + str(v) + '}\n')
    nm = {'nsB3': 'Leray criterion (B3)', 'mordellWeil': 'Mordell--Weil (MW)'}
    nmpt = {'nsB3': 'critério de Leray (B3)', 'mordellWeil': 'Mordell--Weil (MW)'}
    closed = [x for x in lac if x['estado'] in ('VERIFIED', 'CLOSED_MATH')]
    pend = [x for x in lac if x['estado'] == 'VERIFICATION_REQUIRED']
    def why(x):
        o = GS_STATE['obrigacoes'].get(x['obrigacao'], {})
        fs = sorted({f for ev in o.get('evidencia_kernel', []) for f in ev.get('fecho_alterado_ou_nao_auditado', [])})
        return fs
    SP = (H['commit'] if H else PINFULL)[:7]
    en = ['At commit \\texttt{' + SP + '} the joint classical closure of the seven targets is ' + FR['final_root_classical'] + '. ']
    pt = ['No commit \\texttt{' + SP + '} o fechamento clássico conjunto dos sete alvos é ' + FR['final_root_classical'] + '. ']
    en.append('Of the %d fields of \\lean{ClosedMathReal.Lacunas}, %d %s closed in the registry: ' % (len(lac), len(closed), 'is' if len(closed) == 1 else 'are') +
              ', '.join(nm.get(x['campo'], x['campo']) + ' (\\st{' + x['estado'] + '})' for x in closed) + '. ')
    pt.append('Dos %d campos de \\D{ATK.ClosedMathReal.Lacunas}, %d %s no registro: ' % (len(lac), len(closed), 'está fechado' if len(closed) == 1 else 'estão fechados') +
              ', '.join(nmpt.get(x['campo'], x['campo']) + ' (\\st{' + x['estado'] + '})' for x in closed) + '. ')
    supplied_terms = GS_STATE.get('provas_internas_ClosedMathReal', [])
    if supplied_terms:
        en.append('The constructor supplies the following proof terms internally, separately from its remaining fields: ' +
                  ', '.join(nm.get(x['campo_suprido'], x['campo_suprido']) + ' (' + x['estado'] + ')' for x in supplied_terms) + '. ')
        pt.append('O construtor utiliza internamente os seguintes termos de prova, separados dos campos restantes: ' +
                  ', '.join(nmpt.get(x['campo_suprido'], x['campo_suprido']) + ' (' + x['estado'] + ')' for x in supplied_terms) + '. ')
    for x in pend:
        fs = why(x)
        en.append(nm.get(x['campo'], x['campo']) + ' has a proof accepted by the kernel on earlier sources (\\D{ATK.MordellWeilGeral.mordellWeil}); it is \\st{VERIFICATION_REQUIRED} at this commit because files of its import closure (' +
                  ', '.join('\\file{' + f + '}' for f in fs) + ') changed after the seal, and it returns to the closed fields when the gate recompiles it. ')
        pt.append(nmpt.get(x['campo'], x['campo']) + ' tem prova aceita pelo kernel sobre fontes anteriores (\\D{ATK.MordellWeilGeral.mordellWeil}); está em \\st{VERIFICATION_REQUIRED} neste commit porque arquivos do seu fecho de imports (' +
                  ', '.join('\\F{' + f + '}' for f in fs) + ') mudaram depois do selo, e volta aos campos fechados quando o gate o recompilar. ')
    en.append('The remaining %d fields are open. ' % (len(lac) - len(closed) - len(pend)))
    pt.append('Os %d campos restantes estão abertos. ' % (len(lac) - len(closed) - len(pend)))
    with open(os.path.join(OUT, 'estado-en.tex'), 'w') as f:
        f.write(''.join(en) + '\n')
    with open(os.path.join(OUT, 'estado-pt.tex'), 'w') as f:
        f.write(''.join(pt) + '\n')
    for p in PROB:
        with open(os.path.join(OUT, SLUG[p] + '-en.tex'), 'w') as f:
            f.write('% generated by gen_solucoes.py from ' + PINFULL + ' -- do not edit\n' + section(p, 'en') + '\n')
        with open(os.path.join(BOOK, 'rota-' + SLUG[p] + '.tex'), 'w') as f:
            f.write('% gerado por papers/05-solucoes/gen_solucoes.py a partir de ' + PINFULL + ' -- não editar\n' + section(p, 'pt') + '\n')
    miss = [i for i, (r, l) in LOC.items() if r is None and BYID[i]['problema'] in PROB and not (BYID[i].get('arquivo') or '').startswith('atk-kernel/Mathlib/')]
    print('links:', len(ELOS), 'not located:', miss)
    print(json.dumps(prov, ensure_ascii=False))


main()

