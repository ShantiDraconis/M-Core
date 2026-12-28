#!/usr/bin/env python3
"""Map every statement of the ten M-Core PDFs to its Lean declaration and kernel state.

Inputs (all read from the working tree of the repository, at HEAD; nothing is compiled):
  - LaTeX sources of papers 01-03, the book (04) and the seven solution articles (05-1..7),
    with their \\input files, including the generated route tables;
  - every *.lean file of the repository (declaration index with namespaces, file:line);
  - atk-kernel/audits/auditoria_axiomas.tsv + atk-kernel/audits/provenance.json
    (Railway audit of the whole atk-kernel: per-theorem axioms and sha256 of every audited file);
  - registro/KERNEL_DELTA.json (gate batches: per-theorem axioms and sha256 per module);
  - papers/04-livro/gerado/axiomas.json (local `#print axioms` of the book, commit in proveniencia.tex);
  - atk-kernel/FINAL_ROOT/FINAL_ROOT.json (registry state of the 169 links);
  - papers/mapa-enunciados/alvos_manuais.json (target types written by hand for statements
    that have no Lean declaration yet).

Rules (the project's eight states, never null):
  * A declaration is VERIFIED when an audit record lists it with only the standard axioms
    (propext, Classical.choice, Quot.sound) and the file it lives in has, at HEAD, the same
    sha256 as in that record. A definition/structure is VERIFIED when its file was compiled in
    such a record with the same sha256 (the kernel type-checked it).
  * Same declaration, file changed since the record -> VERIFICATION_REQUIRED.
  * Declaration present at HEAD without any build record -> VERIFICATION_REQUIRED.
  * Body containing `sorry`/`admit` -> PROOF_REQUIRED.
  * Registry states from FINAL_ROOT.json (CLOSED_MATH, REFUTED, OPEN_MATH, PARAMETER_UNRESOLVED,
    WITNESS_REQUIRED, PROOF_REQUIRED) are kept as the obligation-level state; a registry
    VERIFIED/CLOSED_MATH whose file changed since the audit is reported VERIFICATION_REQUIRED.
  * A statement with no Lean declaration gets PROOF_REQUIRED (or OPEN_MATH for the open
    problems themselves) together with the exact Lean type a kernel-accepted term would need.
  * A statement's state is the weakest state among its declarations.
Nothing here moves a state to CLOSED_MATH: only the registry (kernel certificate) does.

Usage: python3 papers/mapa-enunciados/gen_mapa.py   (from anywhere inside the repo)
"""
import hashlib, json, os, re, subprocess, sys
from collections import Counter, defaultdict

ROOT = subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True,
                      cwd=os.path.dirname(os.path.abspath(__file__))).stdout.strip()
HERE = os.path.join(ROOT, 'papers', 'mapa-enunciados')
# the Lean sources are read from the working tree; they must equal the main commit recorded here
HEAD = (subprocess.run(['git', '-C', ROOT, 'merge-base', 'HEAD', 'origin/main'], capture_output=True, text=True).stdout.strip()
        or subprocess.run(['git', '-C', ROOT, 'rev-parse', 'HEAD'], capture_output=True, text=True).stdout.strip())
P = lambda *a: os.path.join(ROOT, *a)
STD = {'propext', 'Classical.choice', 'Quot.sound'}
STATES = ['OPEN_MATH', 'PARAMETER_UNRESOLVED', 'WITNESS_REQUIRED', 'PROOF_REQUIRED',
          'VERIFICATION_REQUIRED', 'REFUTED', 'VERIFIED', 'CLOSED_MATH']
RANK = {s: i for i, s in enumerate(STATES)}
RANK['VERIFIED_EXTERNAL'] = RANK['VERIFICATION_REQUIRED']
RANK['CLOSED_FDE'] = RANK['VERIFIED']

DOCS = [
    ('01-final-root', 'papers/01-final-root/final-root.tex', 'papers/pdf/01-final-root.pdf'),
    ('02-veritas', 'papers/02-veritas/veritas.tex', 'papers/pdf/02-veritas.pdf'),
    ('03-rh-criteria', 'papers/03-rh-criteria/rh-criteria.tex', 'papers/pdf/03-rh-criteria.pdf'),
    ('04-livro', 'papers/04-livro/livro.tex', 'papers/pdf/04-livro.pdf'),
] + [('05-solucao-%d-%s' % (i, s), 'papers/05-solucoes/%d-%s.tex' % (i, s), 'papers/pdf/05-solucao-%d-%s.pdf' % (i, s))
     for i, s in enumerate(['rh', 'pnp', 'ns', 'ym', 'bsd', 'hodge', 'beal'], 1)]

ENV_EN = ['theorem', 'proposition', 'lemma', 'corollary', 'definition', 'conjecture']
ENV_PT = ['teorema', 'proposicao', 'lema', 'corolario', 'metateorema', 'definicao', 'obrigacao',
          'lacuna', 'refutacao', 'conjectura']
ENVS = ENV_EN + ENV_PT
COUNT_ONLY = ['remark', 'example', 'observacao']
PRINTED = {'theorem': 'Theorem', 'proposition': 'Proposition', 'lemma': 'Lemma', 'corollary': 'Corollary',
           'definition': 'Definition', 'conjecture': 'Conjecture', 'teorema': 'Teorema', 'proposicao': 'Proposição',
           'lema': 'Lema', 'corolario': 'Corolário', 'metateorema': 'Metateorema', 'definicao': 'Definição',
           'obrigacao': 'Obrigação', 'lacuna': 'Lacuna', 'refutacao': 'Refutação', 'conjectura': 'Conjectura'}
KIND = {'theorem': 'theorem', 'teorema': 'theorem', 'metateorema': 'theorem', 'proposition': 'proposition',
        'proposicao': 'proposition', 'lemma': 'lemma', 'lema': 'lemma', 'corollary': 'corollary',
        'corolario': 'corollary', 'definition': 'definition', 'definicao': 'definition',
        'obrigacao': 'obligation', 'lacuna': 'gap', 'refutacao': 'refutation', 'conjecture': 'conjecture',
        'conjectura': 'conjecture'}


def sha256(path):
    try:
        return hashlib.sha256(open(path, 'rb').read()).hexdigest()
    except OSError:
        return None


# ------------------------------------------------------------------ Lean index
DECL_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
                     r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+([^\s:({\[⦃]+)")
NS_RE = re.compile(r'^\s*namespace\s+(\S+)')
SEC_RE = re.compile(r'^\s*(?:noncomputable\s+)?section\b')
END_RE = re.compile(r'^\s*end\b\s*(\S*)')
SKIP = ('/.lake/', '/lake-packages/', '/node_modules/')


def strip_comments(src):
    src = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), src, flags=re.S)
    return '\n'.join(l.split('--')[0] for l in src.split('\n'))


def result_is_sort(head):
    """True when the declared result type (after the last top-level ':') is Prop/Type/Sort or ends in → Prop."""
    depth, last = 0, -1
    for i, ch in enumerate(head):
        if ch in '([{⦃⟨':
            depth += 1
        elif ch in ')]}⦄⟩':
            depth -= 1
        elif ch == ':' and depth == 0:
            last = i
    if last < 0:
        return False
    res = head[last + 1:].strip()
    return bool(re.search(r'(^|→\s*)(Prop|Type\*?|Sort\b.*)\s*$', res))


def lean_index():
    idx = defaultdict(list)
    files = subprocess.run(['git', '-C', ROOT, 'ls-files', '*.lean'], capture_output=True, text=True).stdout.split()
    for rel in files:
        if any(s in '/' + rel for s in SKIP):
            continue
        try:
            raw = open(P(rel), encoding='utf-8', errors='replace').read()
        except OSError:
            continue
        lines = strip_comments(raw).split('\n')
        stack, decls = [], []
        for i, l in enumerate(lines):
            m = NS_RE.match(l)
            if m:
                stack.append(m.group(1)); continue
            if SEC_RE.match(l):
                stack.append(''); continue
            m = END_RE.match(l)
            if m and not l.strip().startswith('end_'):
                if stack:
                    stack.pop()
                continue
            m = DECL_RE.match(l)
            if m:
                kind, name = m.group(1), m.group(2)
                if name.startswith('_root_.'):
                    full = name[len('_root_.'):]
                else:
                    full = '.'.join([s for s in stack if s] + [name])
                decls.append([full, rel, i + 1, kind])
        for k, d in enumerate(decls):
            end = decls[k + 1][2] - 1 if k + 1 < len(decls) else len(lines)
            body = '\n'.join(lines[d[2] - 1:end])
            d.append(bool(re.search(r'\b(sorry|admit)\b', body)))
            head = body.split(':=')[0]
            isprop = d[3] in ('structure', 'inductive', 'class') or (d[3] in ('def', 'abbrev', 'opaque') and result_is_sort(head))
            idx[d[0]].append({'nome': d[0], 'arquivo': rel, 'linha': d[2], 'tipo': d[3], 'sorry': d[4], 'define_tipo': isprop})
    return idx


# ------------------------------------------------------------------ audit records
def load_audits():
    tsv = {}
    for l in open(P('atk-kernel/audits/auditoria_axiomas.tsv'), encoding='utf-8'):
        f = l.rstrip('\n').split('\t')
        if f[0] == 'TEOREMA':
            ax = [a.strip() for a in f[3].strip('[]').split(',') if a.strip()]
            tsv[f[2]] = (f[1], ax)
    prov = json.load(open(P('atk-kernel/audits/provenance.json')))
    kd = json.load(open(P('registro/KERNEL_DELTA.json')))
    kdax = {}  # theorem -> (axioms, file, sha256, deploy)
    kdfile = {}
    for mod, v in kd['modulos'].items():
        for h in v.get('historico', []):
            if h.get('estado') == 'COMPILADO' and h.get('compilou'):
                kdfile[h['arquivo']] = (h.get('sha256'), (h.get('implantacao') or h.get('commit_fonte') or '')[:8])
                for t, ax in (h.get('axiomas') or {}).items():
                    kdax[t] = (ax, h['arquivo'], h.get('sha256'), (h.get('implantacao') or h.get('commit_fonte') or '')[:8])
    book = {}
    bax = json.load(open(P('papers/04-livro/gerado/axiomas.json')))
    for _, r in bax.items():
        for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", r.get('saida', '')):
            book[m.group(1)] = [a.strip() for a in m.group(2).split(',') if a.strip()]
        for m in re.finditer(r"'([^']+)' does not depend on any axioms", r.get('saida', '')):
            book[m.group(1)] = []
    replay = {}
    import glob
    for f in sorted(glob.glob(P('docs', '*.json'))):
        try:
            dd = json.load(open(f))
        except Exception:
            continue
        if isinstance(dd, dict) and isinstance(dd.get('modules'), list):
            for m in dd['modules']:
                if isinstance(m, dict) and m.get('status') == 'KERNEL_OK' and (m.get('digests') or {}).get('lean'):
                    replay[m['digests']['lean']] = (m['module'], os.path.relpath(f, ROOT))
    bcommit = re.search(r'livrocommit\}\{(\w+)\}', open(P('papers/04-livro/gerado/proveniencia.tex')).read()).group(1)
    return tsv, prov, kdax, kdfile, book, bcommit, replay


def git_blob_sha256(rev, path):
    r = subprocess.run(['git', '-C', ROOT, 'show', f'{rev}:{path}'], capture_output=True)
    return hashlib.sha256(r.stdout).hexdigest() if r.returncode == 0 else None


# ------------------------------------------------------------------ LaTeX
def expand(path, seen=None, main_dir=None):
    seen = seen or set()
    main_dir = main_dir or os.path.dirname(path)
    if path in seen or not os.path.exists(path):
        return ''
    seen.add(path)
    txt = open(path, encoding='utf-8', errors='replace').read()
    txt = '\n'.join(l if not l.lstrip().startswith('%') else '' for l in txt.split('\n'))
    base = os.path.dirname(path)

    def rep(m):
        f = m.group(1)
        if not f.endswith('.tex'):
            f += '.tex'
        # LaTeX resolves \\input relative to the main file's directory; fall back to the including file's
        cand = os.path.normpath(os.path.join(main_dir, f))
        if not os.path.exists(cand):
            cand = os.path.normpath(os.path.join(base, f))
        return '\n%%BEGIN_INPUT ' + os.path.relpath(cand, ROOT) + '\n' + expand(cand, seen, main_dir) + '\n%%END_INPUT\n'
    return re.sub(r'\\(?:input|include)\{([^}]+)\}', rep, txt)


CITE_RE = re.compile(r'\\(?:lean|D)\{((?:[^{}]|\{[^{}]*\})+)\}')
LST_RE = re.compile(r'(?:theorem|lemma|def|structure|abbrev)\s+([A-Za-z_][\w.\'₀-₉]*)')


def clean_name(s):
    s = s.replace('\\_', '_').replace('{}', '').replace('\\allowbreak', '').strip()
    s = re.sub(r'\\[a-zA-Z]+', '', s).replace('{', '').replace('}', '').strip()
    return s


NOT_DECL = {'propext', 'Classical.choice', 'Quot.sound', 'sorry', 'sorryAx', 'admit', 'axiom', 'by_contra', 'cases',
            'decide', 'rfl', 'fin', 'meio', 'pro', 'contra', 'rootExistence', 'sources_sha256', 'verificacao_feita',
            'worker_returned_unverified', 'returned.resposta.lean', 'ATK'}
MATHLIB = {'RiemannHypothesis': 'Mathlib: NumberTheory/LSeries/RiemannZeta (def)',
           'riemannZeta': 'Mathlib: NumberTheory/LSeries/RiemannZeta (def)',
           'Filter.Tendsto': 'Mathlib: Order/Filter (def)', 'Turing.FinTM2': 'Mathlib: Computability/TMComputable (structure)',
           'FermatLastTheorem': 'Mathlib: NumberTheory/FLT/Basic (def)',
           'fermatLastTheoremThree': 'Mathlib: NumberTheory/FLT/Three (theorem)',
           'fermatLastTheoremFour': 'Mathlib: NumberTheory/FLT/Four (theorem)',
           'Classical.em': 'Lean core (theorem)', 'Iff.rfl': 'Lean core (theorem)'}
NSMOD = {'ATK.FinalRootSpec', 'MCore.GlobalVerification', 'ATK.ClosedMathReal', 'MCore.GlobalVerification.V2', 'ATK.HerancaRH'}
ALIAS = {'FINAL_ROOT': 'ATK.FinalRootSpec.FINAL_ROOT', 'FinalRootSpec': 'ATK.FinalRootSpec',
         'GlobalVerification': 'MCore.GlobalVerification', 'ClosedMathReal': 'ATK.ClosedMathReal'}


def cites(txt):
    out = []
    for m in CITE_RE.finditer(txt):
        for part in re.split(r',\s*', m.group(1)):
            n = clean_name(part)
            if n and n not in NOT_DECL and re.match(r'^[A-Za-z_][\w.\'₀-₉!?]*$', n):
                out.append(n)
    for m in re.finditer(r'\\begin\{lstlisting\}(.*?)\\end\{lstlisting\}', txt, re.S):
        out += [n for n in LST_RE.findall(m.group(1)) if n not in NOT_DECL]
    seen, res = set(), []
    for n in out:
        if n not in seen:
            seen.add(n); res.append(n)
    return res


def plain(s, n=420):
    s = re.sub(r'\\label\{[^}]*\}', '', s)
    s = re.sub(r'\\leannames\{(?:[^{}]|\{[^{}]*\})*\}', '', s)
    s = re.sub(r'\s+', ' ', s).strip()
    return s if len(s) <= n else s[:n - 1] + '…'


def number_envs(txt):
    """Theorem-like environments with their printed numbers (shared counter, reset per section/chapter)."""
    book = 'chapter' in txt and '\\chapter' in txt
    tok = re.compile(r'\\(chapter|section|appendix)\b(\*)?|\\begin\{(' + '|'.join(ENVS + COUNT_ONLY) + r')\}(\[)?|%%BEGIN_INPUT (\S+)|%%END_INPUT')
    sec, app, cnt, out, files = 0, False, 0, [], ['?']
    for m in tok.finditer(txt):
        if m.group(5):
            files.append(m.group(5)); continue
        if m.group(0) == '%%END_INPUT':
            files.pop(); continue
        c = m.group(1)
        if c == 'appendix':
            app, sec = True, 0; continue
        if c in ('chapter', 'section'):
            if m.group(2):
                continue
            if (book and c == 'chapter') or (not book and c == 'section'):
                sec += 1; cnt = 0
            continue
        env = m.group(3)
        if env in COUNT_ONLY:
            cnt += 1; continue
        start = m.end() - (1 if m.group(4) else 0)
        opt = ''
        if m.group(4):
            depth, j = 0, start
            while j < len(txt):
                if txt[j] == '[' and depth == 0 and j == start:
                    depth = 1
                elif txt[j] == '{':
                    depth += 1
                elif txt[j] == '}':
                    depth -= 1
                elif txt[j] == ']' and depth == 1:
                    break
                j += 1
            opt, start = txt[start + 1:j], j + 1
        e = txt.find('\\end{' + env + '}', start)
        body = txt[start:e]
        after = txt[e + len(env) + 6:e + len(env) + 6 + 700].split('\n\n')[0]
        cnt += 1
        lab = re.search(r'\\label\{([^}]*)\}', opt + body)
        secl = (chr(64 + sec) if app else str(sec))
        stp = re.findall(r'\\estado\{([A-Z_\\]+)\}', body + after) or re.findall(r'\\st\{([A-Z_\\]+)\}', opt)
        out.append({'estado_impresso_no_pdf': stp[0].replace('\\_', '_') if stp else '', 'ambiente': env, 'tipo': KIND[env], 'numero': f'{secl}.{cnt}', 'rotulo': lab.group(1) if lab else '',
                    'titulo': plain(opt, 160), 'texto': plain(body), 'fonte_tex': files[-1],
                    'citacoes': cites(opt + body + '\n' + after), 'pos': m.start()})
    return out


ROW_RE = re.compile(r'^\\D\{([^}]+)\} & \\D\{([^}]+)\} & ([^&]*) & \\textsf\{\\scriptsize ([^}]*)\} & (.*?) & \{\\scriptsize (.*)\}\\\\$')


def route_rows(txt):
    rows, cur = [], '?'
    for l in txt.split('\n'):
        if l.startswith('%%BEGIN_INPUT '):
            cur = l.split(' ', 1)[1]
        m = ROW_RE.match(l.strip())
        if m:
            rows.append({'elo': m.group(1), 'nome': m.group(2), 'papel': m.group(3).strip(),
                         'estado_tabela': m.group(4).replace('\\_\\allowbreak{}', '_').replace('\\_', '_'),
                         'fonte_tex': cur})
    return rows


# ------------------------------------------------------------------ resolution + state
def md(s):
    return (s or '').replace('|', '\\|').replace('\n', ' ')


def loc(l):
    if l.get('arquivo'):
        return '`%s:%s` @`%s`' % (l['arquivo'], l['linha'], l['commit'])
    return l.get('origem') or '—'


def write_md(out):
    L = ['# Mapa enunciado → Lean → estado no kernel (10 PDFs do M-Core)', '',
         'Gerado por `papers/mapa-enunciados/gen_mapa.py` no commit `%s`. Nada foi compilado: os estados vêm dos registros '
         'de auditoria já existentes no repositório. Dados completos em `MAPA_ENUNCIADOS.json`.' % out['commit'][:7], '',
         '**Regra de estado (oito estados, nunca NULL).**', '',
         '- `VERIFIED`: a declaração aparece num registro de auditoria só com os axiomas padrão (propext, Classical.choice, Quot.sound) '
         'e o arquivo tem hoje o mesmo sha256 do registro. Definição ou estrutura: `VERIFIED` quando o seu módulo foi compilado nesse registro com o mesmo sha256.',
         '- `VERIFICATION_REQUIRED`: a declaração existe no main, mas o arquivo mudou depois da auditoria, ou só há compilação sem `#print axioms`, ou não há registro.',
         '- `PROOF_REQUIRED`: corpo com `sorry`/`admit`, declarada como `axiom`, ou enunciado sem declaração Lean (o tipo-alvo exato fica na coluna própria).',
         '- `CLOSED_MATH`, `REFUTED`, `OPEN_MATH`, `PARAMETER_UNRESOLVED`, `WITNESS_REQUIRED`: vêm do registro `FINAL_ROOT.json` (certificado do kernel); '
         'um `CLOSED_MATH` cujo arquivo mudou depois da auditoria cai para `VERIFICATION_REQUIRED`.',
         '- Um enunciado que cita só a definição do seu alvo (um `def ... : Prop`) não fica `VERIFIED` por isso: o tipo existe, falta o termo.',
         '- O estado de um enunciado é o mais fraco entre as suas declarações. Este mapa não move nada para `CLOSED_MATH`.', '',
         'Auditoria de referência: `%s` (commit auditado `%s`, %d teoremas OK, %d arquivos selados em `provenance.json`). '
         'Fechamento clássico no registro: **%s**.' % (out['auditoria']['tsv'], (out['auditoria']['commit_auditado'] or '')[:7],
                                                   out['auditoria']['teoremas_ok'], out['auditoria']['arquivos_selados'], out['final_root_classical']), '',
         '## Contagem por estado', '', '| Documento | Páginas | Unidades | ' + ' | '.join(STATES) + ' |',
         '|' + '---|' * (3 + len(STATES))]
    for d in out['documentos']:
        L.append('| %s | %s | %d | ' % (d['documento'], d['paginas'], d['unidades']) + ' | '.join(str(d['por_estado'][s]) for s in STATES) + ' |')
    L.append('| **Total** | | **%d** | ' % out['total_unidades'] + ' | '.join('**%d**' % out['por_estado'][s] for s in STATES) + ' |')
    L += ['', 'Declarações Lean distintas citadas: %d (' % out['declaracoes_distintas'] +
          ', '.join('%s %d' % (s, n) for s, n in out['declaracoes_por_estado'].items() if n) + ').', '',
          'Unidades: *enunciado* = ambiente numerado do PDF (teorema, proposição, lema, definição, obrigação, lacuna, refutação), '
          'com o número impresso conferido no PDF; *passo_da_rota* = linha das tabelas de rota geradas do FINAL_ROOT; '
          '*citacao_no_texto* = declaração citada fora desses dois.', '']
    U = out['unidades']
    vr = Counter()
    for u in U:
        if u['estado'] == 'VERIFICATION_REQUIRED':
            ev = ' '.join(l.get('evidencia', '') for l in u['lean'])
            vr['compilado no conteúdo atual (replay de 26/12), falta só `#print axioms`' if 'COMPILADO_CONTEUDO_ATUAL' in ev else
               'compilado no gate com o sha256 atual, sem `#print axioms`' if 'COMPILADO no gate' in ev else
               'auditado antes; o arquivo mudou depois' if 'mudou' in ev else 'sem registro de build para o conteúdo atual'] += 1
    L += ['### O que falta nas unidades `VERIFICATION_REQUIRED`', '', '| Situação | Unidades |', '|---|---|'] + \
         ['| %s | %d |' % (k, v) for k, v in vr.most_common()] + ['']
    div = [u for u in U if u.get('estado_impresso_no_pdf') and u['estado_impresso_no_pdf'] != u['estado']
           and not (u['estado_impresso_no_pdf'] == 'CLOSED_FDE' and u['estado'] == 'VERIFIED')]
    L += ['## Divergências entre o estado impresso no PDF e o estado de hoje', '',
          '%d unidades (`CLOSED_FDE` impresso conta como igual a `VERIFIED` com registro `CLOSED_FDE`).' % len(div), '',
          '| Unidade | Impresso | Hoje | Declaração | Motivo |', '|---|---|---|---|---|']
    for u in div:
        l = u['lean'][0] if u['lean'] else {}
        L.append('| %s %s | %s | %s | `%s` | %s |' % (u['id'], u.get('numero', u.get('elo', '')), u['estado_impresso_no_pdf'], u['estado'],
                                                  l.get('declaracao') or l.get('nome_citado', ''), md(l.get('evidencia', ''))[:160]))
    for d in out['documentos']:
        L += ['', '## %s (%s páginas)' % (d['documento'], d['paginas']), '']
        en = [u for u in U if u['documento'] == d['documento'] and u['unidade'] == 'enunciado']
        if en:
            L += ['### Enunciados numerados', '', '| Nº | Tipo | Título / texto | Lean | Local | Estado | Tipo-alvo que falta |', '|---|---|---|---|---|---|---|']
            for u in en:
                ls = u['lean'] or [{}]
                names = '<br>'.join('`%s`' % (l.get('declaracao') or l.get('nome_citado')) for l in ls if l) or '—'
                locs = '<br>'.join(loc(l) for l in ls if l) or '—'
                L.append('| %s | %s | %s | %s | %s | **%s** | %s |' % (u['numero'], u['ambiente'], md((u['titulo'] + ': ' if u['titulo'] else '') + u['texto'])[:220],
                                                                   names, locs, u['estado'], md(u.get('tipo_alvo_faltante', ''))))
        rt = [u for u in U if u['documento'] == d['documento'] and u['unidade'] == 'passo_da_rota']
        if rt:
            L += ['', '### Passos da rota (tabelas geradas do FINAL_ROOT)', '', '| Elo | Papel | Lean | Local | Estado | Falta |', '|---|---|---|---|---|---|']
            for u in rt:
                l = u['lean'][0]
                L.append('| %s | %s | `%s` | %s | **%s** | %s |' % (u['elo'], md(u['papel']), l.get('declaracao') or l['nome_citado'], loc(l), u['estado'], md(u.get('tipo_alvo_faltante', ''))[:160]))
        ct = [u for u in U if u['documento'] == d['documento'] and u['unidade'] == 'citacao_no_texto']
        if ct:
            L += ['', '### Outras declarações citadas no texto', '', '| Lean | Local | Estado |', '|---|---|---|']
            for u in ct:
                l = u['lean'][0]
                L.append('| `%s` | %s | %s |' % (l.get('declaracao') or l['nome_citado'], loc(l), u['estado']))
    open(os.path.join(HERE, 'MAPA_ENUNCIADOS.md'), 'w').write('\n'.join(L) + '\n')


def main():
    idx = lean_index()
    bysuffix = defaultdict(list)
    for full, lst in idx.items():
        parts = full.split('.')
        for i in range(1, len(parts)):
            bysuffix['.'.join(parts[i:])].append(full)
    tsv, prov, kdax, kdfile, book, bcommit, replay = load_audits()
    namespaces = defaultdict(set)
    for full, lst in idx.items():
        parts = full.split('.')
        for i in range(1, len(parts)):
            for d in lst:
                namespaces['.'.join(parts[:i])].add(d['arquivo'])
    for full in list(namespaces):
        if len(namespaces[full]) > 6:
            namespaces[full] = set(sorted(namespaces[full])[:6])
    pfiles = prov['files']
    audited_files = {d['arquivo'] for lst in idx.values() for d in lst if d['nome'] in tsv}
    FR = json.load(open(P('atk-kernel/FINAL_ROOT/FINAL_ROOT.json')))
    fr_by_name = defaultdict(list)
    for e in FR['elos']:
        fr_by_name[e['nome']].append(e)
    fr_by_id = {e['id']: e for e in FR['elos']}
    manual = json.load(open(os.path.join(HERE, 'alvos_manuais.json'), encoding='utf-8'))
    shacache = {}

    def cur_sha(rel):
        if rel not in shacache:
            shacache[rel] = sha256(P(rel))
        return shacache[rel]

    def resolve(name, hint_files):
        if name in idx:
            c = [name]
        else:
            c = sorted(set(bysuffix.get(name, [])))
        if not c:
            return None, []
        if len(c) > 1:
            pref = [x for x in c if any(d['arquivo'] in hint_files for d in idx[x])]
            if len(pref) == 1:
                c = pref
            else:
                pref = [x for x in c if x.startswith('ATK.') or x.startswith('MCore.')]
                c = pref or c
        cands = [d for x in c for d in idx[x]]
        cands.sort(key=lambda d: (not d['arquivo'].startswith('atk-kernel/ATK/'), '/papers/' in '/' + d['arquivo'], d['arquivo']))
        return cands[0], [f"{d['nome']} ({d['arquivo']}:{d['linha']})" for d in cands[1:6]]

    def decl_state(d):
        """state + evidence for one located declaration."""
        rel = d['arquivo']
        kr = rel[len('atk-kernel/'):] if rel.startswith('atk-kernel/') else None
        now = cur_sha(rel)
        if d['sorry']:
            return 'PROOF_REQUIRED', 'corpo contém sorry/admit no main'
        if d['tipo'] == 'axiom':
            return 'PROOF_REQUIRED', 'declarada como axiom (hipótese, não prova)'
        ev = []
        if d['nome'] in tsv:
            ok, ax = tsv[d['nome']]
            same = kr is not None and pfiles.get(kr) == now
            if ok == 'OK' and set(ax) <= STD:
                if same:
                    return 'VERIFIED', 'auditoria_axiomas.tsv (%s, Railway, 16007 OK): %s; sha256 do arquivo = provenance.json' % (prov.get('commit_at_freeze', '')[:7], '[' + ', '.join(ax) + ']')
                ev.append('auditoria 16007 OK, mas o arquivo mudou depois da auditoria')
            else:
                return 'PROOF_REQUIRED', 'axiomas fora do padrão: %s' % ax
        if d['nome'] in kdax:
            ax, f, s, dep = kdax[d['nome']]
            if set(ax) <= STD and s == now:
                return 'VERIFIED', 'KERNEL_DELTA (implantação %s): [%s]; sha256 igual' % (dep, ', '.join(ax))
            if set(ax) <= STD:
                ev.append('KERNEL_DELTA %s, arquivo mudou depois' % dep)
        if d['nome'] in book:
            ax = book[d['nome']]
            if set(ax) <= STD and git_blob_sha256(bcommit, rel) == now:
                return 'VERIFIED', '#print axioms do livro (build local @%s): [%s]; arquivo igual' % (bcommit, ', '.join(ax))
            if set(ax) <= STD:
                ev.append('#print axioms do livro @%s, arquivo mudou depois' % bcommit)
        if d['tipo'] in ('def', 'abbrev', 'structure', 'inductive', 'class', 'instance', 'opaque'):
            if rel in audited_files and kr is not None and pfiles.get(kr) == now:
                return 'VERIFIED', 'definição tipada pelo kernel no build da auditoria 16007 (módulo auditado, sha256 igual)'
            if rel in kdfile and kdfile[rel][0] == now:
                return 'VERIFIED', 'definição tipada pelo kernel no gate (implantação %s, sha256 igual)' % kdfile[rel][1]
        if now in replay:
            ev.insert(0, 'COMPILADO_CONTEUDO_ATUAL: %s KERNEL_OK em %s (compilação do conteúdo atual, sem #print axioms)' % replay[now])
        if rel in kdfile and kdfile[rel][0] == now:
            ev.append('módulo COMPILADO no gate (implantação %s, sha256 igual), sem #print axioms para esta declaração' % kdfile[rel][1])
        return 'VERIFICATION_REQUIRED', '; '.join(ev) or 'existe no main sem registro de build/auditoria para o conteúdo atual'

    def full_state(name, hint_files, elo_id=None):
        if name in ALIAS:
            r = full_state(ALIAS[name], hint_files, elo_id)
            r['nome_citado'] = name
            return r
        if elo_id is None and name in fr_by_id and name not in idx:
            r = full_state(fr_by_id[name]['nome'], hint_files, elo_id=name)
            r['nome_citado'] = name
            return r
        if name in MATHLIB:
            return {'nome_citado': name, 'declaracao': name, 'origem': 'Mathlib/Lean core', 'arquivo': None, 'linha': None,
                    'commit': 'mathlib ' + FR.get('mathlib', '')[:7], 'estado': 'VERIFIED',
                    'evidencia': MATHLIB[name] + '; dependência fixada em lake-manifest.json e compilada no build da auditoria; não reconferida individualmente aqui'}
        if name in NSMOD or (name not in idx and name in namespaces):
            fs = sorted(namespaces.get(name, set()))
            sts = [decl_state({'nome': name, 'arquivo': f, 'linha': 1, 'tipo': 'def', 'sorry': False})[0] for f in fs]
            st = min(sts, key=lambda x: RANK[x]) if sts else 'VERIFICATION_REQUIRED'
            return {'nome_citado': name, 'declaracao': name, 'tipo_lean': 'namespace/módulo', 'arquivo': fs[0] if fs else None,
                    'linha': 1 if fs else None, 'commit': HEAD[:7], 'estado': st,
                    'evidencia': 'módulo/namespace citado como um todo; estado = o do(s) arquivo(s): ' + ', '.join(fs[:4])}
        reg = None
        if elo_id and elo_id in fr_by_id:
            reg = fr_by_id[elo_id]
        elif name in fr_by_name:
            reg = fr_by_name[name][0]
        d, alt = resolve(name, hint_files)
        rec = {'nome_citado': name}
        if d is None and reg and reg.get('arquivo'):
            # declarations produced by a command (e.g. compor_incond) are not seen by the line index: use the
            # registry's file and the audit record of the full name
            ln = reg.get('linha')
            if not ln:
                try:
                    tail = reg['nome'].split('.')[-1]
                    ln = next(i + 1 for i, l in enumerate(open(P(reg['arquivo']), encoding='utf-8')) if tail in l)
                except (OSError, StopIteration):
                    ln = None
            d = {'nome': reg['nome'], 'arquivo': reg['arquivo'], 'linha': ln, 'tipo': 'theorem', 'sorry': False}
            dstate, dev = decl_state(d)
            dev = 'declaração gerada por comando (arquivo do registro FINAL_ROOT); ' + dev
        elif d is None:
            ext = name in book and set(book[name]) <= STD
            rec.update({'declaracao': None, 'arquivo': None, 'linha': None, 'commit': HEAD[:7]})
            if ext:
                rec.update({'estado': 'VERIFIED', 'origem': 'Mathlib/Lean (fora do repositório)',
                            'evidencia': '#print axioms do livro @%s: [%s]' % (bcommit, ', '.join(book[name]))})
            else:
                rec.update({'estado': 'VERIFICATION_REQUIRED', 'origem': 'não localizada no repositório (Mathlib, Lean core ou nome antigo)',
                            'evidencia': 'sem registro; conferir o nome na Mathlib fixada %s' % FR.get('mathlib', '')[:7]})
            if reg:
                rec['estado_registro'] = reg['estado']; rec['elo'] = reg['id']
                if reg['estado'] not in ('VERIFIED', 'CLOSED_MATH', 'CLOSED_FDE'):
                    rec['estado'] = reg['estado']
            return rec
        else:
            dstate, dev = decl_state(d)
        rec.update({'declaracao': d['nome'], 'tipo_lean': d['tipo'], 'define_tipo': d.get('define_tipo', False), 'arquivo': d['arquivo'], 'linha': d['linha'],
                    'commit': HEAD[:7], 'evidencia': dev})
        if alt:
            rec['outros_candidatos'] = alt
        st = dstate
        if reg:
            rec['elo'] = reg['id']; rec['estado_registro'] = reg['estado']
            r = reg['estado']
            if r == 'CLOSED_MATH':
                st = r if dstate == 'VERIFIED' else 'VERIFICATION_REQUIRED'
            elif r == 'CLOSED_FDE':
                st = dstate
                rec['evidencia'] += '; registro: CLOSED_FDE (fechamento na camada paraconsistente FDE, não é fechamento clássico)'
            elif r == 'VERIFIED':
                st = dstate
            elif r == 'VERIFIED_EXTERNAL':
                st = 'VERIFICATION_REQUIRED'; rec['evidencia'] += '; registro: VERIFIED_EXTERNAL (certificado externo, não reconferido)'
            else:
                st = r  # REFUTED, OPEN_MATH, PROOF_REQUIRED, PARAMETER_UNRESOLVED, WITNESS_REQUIRED
        rec['estado'] = st
        return rec

    docs_out, all_units = [], []
    for slug, tex, pdf in DOCS:
        txt = expand(P(tex))
        hint = set(re.findall(r'\\(?:file|F)\{([^}]+)\}', txt))
        hint |= {('atk-kernel/' + h) for h in hint} | {h.replace('\\_', '_') for h in hint}
        units = []
        for k, e in enumerate(number_envs(txt), 1):
            links = [full_state(n, hint) for n in e['citacoes']]
            u = {'id': f'{slug}:E{k:03d}', 'documento': slug, 'unidade': 'enunciado', **{x: e[x] for x in ('ambiente', 'tipo', 'numero', 'rotulo', 'titulo', 'texto', 'fonte_tex', 'estado_impresso_no_pdf')},
                 'lean': links}
            key = f'{slug}:{e["numero"]}'
            mm = manual.get(key) or manual.get(f'{slug}:{e["rotulo"]}')
            DEFK = ('def', 'abbrev', 'structure', 'inductive', 'class', 'opaque', 'namespace/módulo')
            proofs = [l for l in links if l.get('tipo_lean') in ('theorem', 'lemma', 'instance')
                      or (l.get('origem') or '').startswith('Mathlib') and '(theorem)' in l.get('evidencia', '')
                      or (l.get('elo') in fr_by_id and fr_by_id[l['elo']]['papel'] in ('prova', 'habitante', 'descarga', 'refutacao', 'equivalencia', 'reducao'))
                      or (l.get('tipo_lean') in ('def', 'abbrev') and not l.get('define_tipo') and l.get('estado_registro'))]
            if mm and mm.get('forcar'):
                links = []
            if links and (u['tipo'] == 'definition' or proofs):
                u['estado'] = min((l['estado'] for l in (links if u['tipo'] == 'definition' else proofs)), key=lambda s: RANK[s])
            elif links:
                # only definitions are cited: the target type exists in the kernel, a term of it is what is missing
                pr = e['estado_impresso_no_pdf']
                regs = [l['estado_registro'] for l in links if l.get('estado_registro') and l['estado_registro'] not in ('VERIFIED', 'CLOSED_FDE')]
                u['estado'] = regs[0] if regs else (pr if pr in STATES and pr not in ('VERIFIED', 'CLOSED_MATH') else 'PROOF_REQUIRED')
                u['tipo_alvo_faltante'] = 'o tipo-alvo já está no kernel (' + ', '.join(l.get('declaracao') or l['nome_citado'] for l in links) + '); falta um termo que o habite'
            elif mm:
                u['estado'] = mm['estado']; u['tipo_alvo_faltante'] = mm['tipo_alvo']; u['nota'] = mm.get('nota', '')
                for n in mm.get('lean', []):
                    u['lean'].append(full_state(n, hint))
                if u['lean']:
                    u['estado'] = min([u['estado']] + [l['estado'] for l in u['lean']], key=lambda s: RANK[s])
            else:
                u['estado'] = 'PROOF_REQUIRED'
                u['tipo_alvo_faltante'] = 'SEM_ALVO_MANUAL: escrever o tipo Lean em alvos_manuais.json (%s)' % key
            units.append(u)
        for k, r in enumerate(route_rows(txt), 1):
            st = full_state(r['nome'], hint, elo_id=r['elo'])
            u = {'id': f'{slug}:R{k:03d}', 'documento': slug, 'unidade': 'passo_da_rota', 'elo': r['elo'], 'papel': r['papel'],
                 'fonte_tex': r['fonte_tex'], 'estado_impresso_no_pdf': r['estado_tabela'], 'lean': [st], 'estado': st['estado']}
            if r['elo'] in fr_by_id:
                e = fr_by_id[r['elo']]
                if e['estado'] not in ('VERIFIED', 'CLOSED_MATH', 'CLOSED_FDE', 'REFUTED'):
                    u['tipo_alvo_faltante'] = e.get('nota') or e['nome']
            units.append(u)
        have = {l['nome_citado'] for u in units for l in u['lean']} | {l.get('declaracao') for u in units for l in u['lean']}
        k = 0
        for n in cites(txt):
            if n in have:
                continue
            st = full_state(n, hint)
            if st.get('declaracao') in have:
                have.add(n); continue
            have |= {n, st.get('declaracao')}
            k += 1
            units.append({'id': f'{slug}:C{k:03d}', 'documento': slug, 'unidade': 'citacao_no_texto', 'lean': [st], 'estado': st['estado']})
        pdfp = P(pdf)
        ptxt = subprocess.run(['pdftotext', '-layout', pdfp, '-'], capture_output=True, text=True).stdout
        for u in units:
            if u['unidade'] == 'enunciado':
                u['numero_confere_no_pdf'] = bool(re.search(PRINTED[u['ambiente']] + r'\s+' + re.escape(u['numero']) + r'\b', ptxt))
        pages = None
        try:
            out = subprocess.run(['pdfinfo', pdfp], capture_output=True, text=True).stdout
            pages = int(re.search(r'Pages:\s+(\d+)', out).group(1))
        except Exception:
            pass
        cnt = Counter(u['estado'] for u in units)
        docs_out.append({'documento': slug, 'fonte': tex, 'pdf': pdf, 'paginas': pages, 'sha256_pdf': sha256(pdfp),
                         'unidades': len(units), 'por_estado': {s: cnt.get(s, 0) for s in STATES},
                         'por_unidade': dict(Counter(u['unidade'] for u in units))})
        all_units += units
    for u in all_units:
        assert u['estado'] in STATES, u
        for l in u['lean']:
            assert l['estado'] in STATES, l
    tot = Counter(u['estado'] for u in all_units)
    decls = {}
    for u in all_units:
        for l in u['lean']:
            k = l.get('declaracao') or l['nome_citado']
            decls[k] = l['estado']
    out = {'schema': 'mcore.mapa-enunciados.v1', 'commit': HEAD, 'gerado_por': 'papers/mapa-enunciados/gen_mapa.py',
           'regra': __doc__.split('Rules')[1].split('Usage')[0].strip(),
           'auditoria': {'tsv': 'atk-kernel/audits/auditoria_axiomas.tsv', 'commit_auditado': prov.get('commit_at_freeze'),
                         'arquivos_selados': len(pfiles), 'teoremas_ok': len(tsv)},
           'final_root_classical': FR['final_root_classical'],
           'documentos': docs_out, 'total_unidades': len(all_units), 'por_estado': {s: tot.get(s, 0) for s in STATES},
           'declaracoes_distintas': len(decls), 'declaracoes_por_estado': {s: Counter(decls.values()).get(s, 0) for s in STATES},
           'unidades': all_units}
    for u in all_units:
        u.pop('pos', None)
    json.dump(out, open(os.path.join(HERE, 'MAPA_ENUNCIADOS.json'), 'w'), ensure_ascii=False, indent=1)
    write_md(out)
    print(json.dumps({k: out[k] for k in ('total_unidades', 'por_estado', 'declaracoes_distintas', 'declaracoes_por_estado')}, ensure_ascii=False))
    for d in docs_out:
        print(d['documento'], d['paginas'], d['unidades'], d['por_unidade'], {k: v for k, v in d['por_estado'].items() if v})
    miss = [u['id'] + ' ' + u['numero'] for u in all_units if 'SEM_ALVO_MANUAL' in u.get('tipo_alvo_faltante', '')]
    nc = [u['id'] + ' ' + u['numero'] for u in all_units if u.get('numero_confere_no_pdf') is False]
    print('numero nao confere:', nc)
    print('sem alvo manual:', len(miss))
    for m in miss:
        print('  ', m)


main()
