#!/usr/bin/env python3
"""Monta os dois pacotes de depósito no Zenodo a partir de um commit do M-Core. Não envia nada.

  python3 papers/zenodo/montar_pacotes.py COMMIT SAIDA

COMMIT: commit do main cujos papers/ contêm os PDFs e as fontes (tudo é lido com git, não da árvore).
SAIDA:  pasta onde ficam zenodo/ (artigos 01–03) e zenodo-solucoes/ (sete artigos de solução + livro).
Cada pacote recebe os PDFs, um zip das fontes, um JSON de metadados por depósito (API do Zenodo),
LEIA-ME.md e SHA256SUMS. A data de publicação fica A_CONFIRMAR: o envio e o DOI são do autor.
"""
import hashlib, io, json, os, re, subprocess, sys, zipfile

COMMIT, OUT = sys.argv[1], sys.argv[2]
ROOT = subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True,
                      cwd=os.path.dirname(os.path.abspath(__file__))).stdout.strip()
FULL = subprocess.run(['git', '-C', ROOT, 'rev-parse', COMMIT], capture_output=True, text=True).stdout.strip()
C7 = FULL[:7]
TREE = 'https://github.com/ShantiDraconis/M-Core/tree/' + FULL
AUTHOR = {'name': 'Fagliari, Tiago', 'orcid': '0009-0006-6874-3910'}
VERSION = '2027-01-01'
ZIPDATE = tuple(int(x) for x in VERSION.split('-')) + (0, 0, 0)


def show(path):
    r = subprocess.run(['git', '-C', ROOT, 'show', f'{FULL}:{path}'], capture_output=True)
    if r.returncode:
        raise SystemExit(f'{path} not in {C7}')
    return r.stdout


def ls(prefix):
    out = subprocess.run(['git', '-C', ROOT, 'ls-tree', '-r', '--name-only', FULL, '--', prefix], capture_output=True, text=True).stdout
    return [p for p in out.split('\n') if p and not p.endswith('.pdf')]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def pages(b):
    p = subprocess.run(['pdfinfo', '-'], input=b, capture_output=True).stdout.decode()
    return int(re.search(r'Pages:\s+(\d+)', p).group(1))


def write(d, name, data):
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, name), 'wb') as f:
        f.write(data if isinstance(data, bytes) else data.encode('utf-8'))


def make_zip(prefix, paths, extra):
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, 'w', zipfile.ZIP_DEFLATED) as z:
        for name, data in extra.items():
            zi = zipfile.ZipInfo(prefix + name, date_time=ZIPDATE); zi.external_attr = 0o644 << 16
            z.writestr(zi, data)
        for p in sorted(paths):
            zi = zipfile.ZipInfo(prefix + p, date_time=ZIPDATE); zi.external_attr = 0o644 << 16
            z.writestr(zi, show(p))
    return buf.getvalue()


SC = json.loads(show('papers/mapa-enunciados/MAPA_ENUNCIADOS.json'))['commit'][:7]  # commit of the printed states
STATE = (f'States as of commit {SC}: after the revision of 1 Jan 2027, every Lean declaration printed as VERIFIED or '
         f'CLOSED_MATH has an audit record with the standard axioms for its current source; links whose source changed '
         f'after the audit are printed as VERIFICATION_REQUIRED. Classical closure of the seven targets: 0/7.')

# ---------------------------------------------------------------- package 1: papers 01-03
D1 = os.path.join(OUT, 'zenodo')
lic1 = ('# Licenses\n\nCopyright (c) 2026 Tiago FAGLIARI (ORCID 0009-0006-6874-3910)\n\n'
        '- The papers (`papers/**/*.tex`, `papers/common/*`, the PDF files, `papers/02-veritas/*.py`, `papers/Makefile`, '
        '`papers/README.md`) are licensed under the Creative Commons Attribution 4.0 International License (SPDX: CC-BY-4.0), '
        'https://creativecommons.org/licenses/by/4.0/\n'
        '- The Lean files (`papers/01-final-root/OutcomeClassical.lean`, `papers/02-veritas/Veritas_lote003.lean`) are licensed '
        'under the Apache License, Version 2.0 (SPDX: Apache-2.0), https://www.apache.org/licenses/LICENSE-2.0\n')
src1 = ['papers/Makefile', 'papers/README.md', 'papers/.gitignore'] + ls('papers/common') + ls('papers/01-final-root') + \
       ls('papers/02-veritas') + ls('papers/03-rh-criteria')
z1 = make_zip('m-core-papers/', [p for p in src1 if subprocess.run(['git', '-C', ROOT, 'cat-file', '-e', f'{FULL}:{p}']).returncode == 0],
              {'LICENSES.md': lic1})
P1 = {'01-final-root': ('FINAL_ROOT: a kernel-checked closure criterion and a no-null status discipline for proof obligations in a multi-repository Lean 4 development',
                        ['Lean 4', 'Mathlib', 'formal verification', 'proof obligations', 'proof assistants', 'kernel checking']),
      '02-veritas': None, '03-rh-criteria': None}
old = {}
for k in P1:
    pdf = show(f'papers/pdf/{k}.pdf')
    write(D1, k + '.pdf', pdf)
    old[k] = pages(pdf)
write(D1, 'm-core-papers-src.zip', z1)
TPL1 = json.loads(show('papers/zenodo/modelos/metadata-papers.json'))
for k, m in TPL1.items():
    md = dict(m)
    md.update({'upload_type': 'publication', 'publication_type': 'preprint', 'access_right': 'open', 'license': 'cc-by-4.0',
               'language': 'eng', 'version': VERSION, 'publication_date': 'A_CONFIRMAR (data do envio)', 'creators': [AUTHOR],
               'related_identifiers': [{'identifier': TREE + '/papers', 'relation': 'isSupplementedBy', 'resource_type': 'software'},
                                       {'identifier': '10.6084/m9.figshare.33990856', 'relation': 'isSupplementTo', 'resource_type': 'software'}],
               'notes': (f'LaTeX sources and Lean files in m-core-papers-src.zip, taken from https://github.com/ShantiDraconis/M-Core at commit {FULL}. '
                         'Build with `make all` in papers/ (pdflatex + bibtex). ' + STATE +
                         ' License: paper text and PDFs CC-BY-4.0; the Lean files in the source archive Apache-2.0 (see LICENSES.md in the archive).'),
               'files': [k + '.pdf', 'm-core-papers-src.zip']})
    write(D1, f'metadata-{k}.json', json.dumps({'metadata': md}, ensure_ascii=False, indent=2) + '\n')

# ---------------------------------------------------------------- package 2: seven solution articles + book
D2 = os.path.join(OUT, 'zenodo-solucoes')
ZN = f'm-core-solucoes-fontes-{C7}.zip'
lic2 = ('# Licenses\n\nCopyright (c) 2026 Tiago FAGLIARI (ORCID 0009-0006-6874-3910)\n\n'
        '- Text, figures and PDFs (papers/05-solucoes, papers/04-livro, papers/common): CC BY 4.0.\n'
        '- Lean statements quoted from atk-kernel/ and the generator scripts: Apache-2.0, as in the repository ShantiDraconis/M-Core.\n\n'
        f'Source commit: {FULL}; route data pinned at 8a92fc1, states as of the commit recorded in papers/mapa-enunciados/MAPA_ENUNCIADOS.json.\n')
src2 = ['papers/Makefile'] + ls('papers/common') + ls('papers/05-solucoes') + ls('papers/04-livro') + \
       ['papers/mapa-enunciados/MAPA_ENUNCIADOS.json', 'papers/mapa-enunciados/gen_mapa.py', 'papers/mapa-enunciados/alvos_manuais.json']
z2 = make_zip('', src2, {'LICENSES.md': lic2})
write(D2, ZN, z2)
TPL2 = json.loads(show('papers/zenodo/modelos/metadata-solucoes.json'))
names2 = []
for k, m in TPL2.items():
    pdf = show(f'papers/pdf/{k}.pdf')
    write(D2, k + '.pdf', pdf)
    old[k] = pages(pdf)
    names2.append(k)
    md = dict(m)
    book = k == '04-livro'
    md.update({'upload_type': 'publication', 'publication_type': 'book' if book else 'preprint', 'creators': [AUTHOR],
               'access_right': 'open', 'license': 'cc-by-4.0', 'language': 'por' if book else 'eng', 'version': 'draft-' + VERSION,
               'publication_date': 'A_CONFIRMAR',
               'related_identifiers': [{'identifier': TREE, 'relation': 'isSupplementedBy', 'resource_type': 'software'},
                                       {'identifier': 'https://github.com/ShantiDraconis/M-Core/tree/8a92fc108b4ce5997a636ce69cdba34671cf9247',
                                        'relation': 'references', 'resource_type': 'software'}]})
    md['description'] = md['description'].replace('STATE_COMMIT', SC)
    md['notes'] = md['notes'].replace('STATE_COMMIT', SC)
    write(D2, f'zenodo-{k}.json', json.dumps({'metadata': md, 'files': [k + '.pdf', ZN]}, ensure_ascii=False, indent=2) + '\n')

# ---------------------------------------------------------------- read-me files and hashes
for d, files in ((D1, ['01-final-root.pdf', '02-veritas.pdf', '03-rh-criteria.pdf', 'm-core-papers-src.zip']), (D2, None)):
    if d == D1:
        lm = ['# Pacote de depósito no Zenodo: artigos 01–03 do M-Core', '',
              f'Montado em {VERSION} por `papers/zenodo/montar_pacotes.py` a partir do commit `{C7}` do main. Nada foi enviado nem publicado.', '',
              '| Arquivo | Páginas |', '|---|---|'] + [f'| `{k}.pdf` | {old[k]} |' for k in ('01-final-root', '02-veritas', '03-rh-criteria')] + [
              '', '- `m-core-papers-src.zip`: fontes LaTeX, `.bib`, `.sty`, `Makefile` e os dois arquivos Lean citados, com `LICENSES.md`. '
              'Em `papers/`: `make 01-final-root/final-root.pdf 02-veritas/veritas.pdf 03-rh-criteria/rh-criteria.pdf`.',
              '- `metadata-*.json`: metadados no formato da API do Zenodo, um depósito por artigo.', '- `SHA256SUMS`: hashes.', '',
              '## Correção de 27/12/2026', '',
              'O artigo 01 passou a imprimir `VERIFICATION_REQUIRED` para a resolução residual (Proposição 8.3 e a linha de '
              '`ResidualResolution.lean` no adendo), porque o arquivo mudou depois da auditoria de axiomas. Os artigos 02 e 03 não mudaram.', '',
              '## Revisão de 01/01/2027', '',
              f'Os estados foram conferidos de novo no commit `{SC}` pelo mapa de enunciados, sem compilar Lean. Seis arquivos citados '
              'no artigo 03 e cinco no artigo 01 mudaram depois da auditoria de axiomas; os enunciados deles passam a '
              '`VERIFICATION_REQUIRED` nesse commit (Teorema 2.1 e Teorema 5.1 do artigo 03, `closedMath_real` e L2 do artigo 01), '
              'com uma caixa de revisão na primeira página. Resumo do artigo 03 ajustado. Autor: "Tiago FAGLIARI". '
              'Data de versão: ' + VERSION + '. O artigo 02 só mudou na data e no autor.', '',
              '## Antes de enviar (passo seu)', '',
              'Licença CC BY 4.0 nos artigos e Apache-2.0 nos `.lean`; autor "Fagliari, Tiago" com ORCID. A data de publicação '
              'é a do envio. Publicar no Zenodo gera um DOI permanente que não pode ser apagado.']
    else:
        lm = ['# Pacote Zenodo: sete artigos de solução e o livro', '',
              f'Montado em {VERSION} por `papers/zenodo/montar_pacotes.py` a partir do commit `{C7}` do main. Nada foi enviado ao Zenodo. '
              'O envio é seu, e um DOI não pode ser apagado depois.', '',
              '| Arquivo | Páginas |', '|---|---|'] + [f'| `{k}.pdf` | {old[k]} |' for k in names2] + [
              '', f'- `{ZN}`: fontes LaTeX, geradores (`05-solucoes`, `04-livro`, `common`, `Makefile`) e o mapa de estados, com `LICENSES.md`. '
              'Em `papers/`: `make -C 05-solucoes all` e `make 04-livro/livro.pdf` (o livro precisa do pacote de português do TeX Live).',
              '- `zenodo-*.json`: metadados de cada depósito (preprint para os artigos, book para o livro), CC BY 4.0, ORCID.', '- `SHA256SUMS`.', '',
              '## Correção de 27/12/2026', '',
              f'As tabelas de rota (artigos e livro) e a seção 2 imprimem agora os estados do commit `{SC}`, tirados do mapa '
              '`papers/mapa-enunciados/MAPA_ENUNCIADOS.json`: 24 elos que o registro dava como VERIFIED ou CLOSED_MATH, mas cuja fonte '
              'mudou depois da auditoria de axiomas, aparecem como VERIFICATION_REQUIRED, com o motivo sob a linha. Mordell–Weil volta a '
              'CLOSED_MATH; a lacuna de NS no livro passa a OPEN_MATH. Os dados da rota continuam fixados no `8a92fc1`.', '',
              '## Revisão de 01/01/2027', '',
              f'Tabelas de rota, seção 2 e nota de revisão da seção 1 com os estados do commit `{SC}`: os enunciados em arquivos que '
              'mudaram depois da auditoria de axiomas (LURNI #456, #453 e cadeia #443–#449) passam a VERIFICATION_REQUIRED, com o motivo. '
              'O critério de Leray na seção 2 de NS deixou de ser impresso como VERIFIED. Caixa de estado: CLOSED_FDE, '
              'VERIFIED_EXTERNAL e CLOSED_AXIOM não são CLOSED_MATH. Autor: "Tiago FAGLIARI". Data de versão: ' + VERSION + '.', '',
              '## Antes de enviar', '',
              '1. A seção 2 de cada artigo é um rascunho para a sua revisão; o resumo de cada artigo ainda não tem texto seu.',
              '2. `publication_date` está como A_CONFIRMAR.', '3. Nome do autor: "Tiago FAGLIARI" nos PDFs; "Fagliari, Tiago" no campo creators dos JSONs (formato sobrenome, nome do Zenodo).', '',
              '## Estado formal', '', 'Fechamento clássico 0/7. Dos 14 campos de `ClosedMathReal.Lacunas`, 2 estão fechados '
              '(B3 VERIFIED, MW CLOSED_MATH); os outros 12 estão abertos.']
    write(d, 'LEIA-ME.md', '\n'.join(lm) + '\n')
    fs = sorted(f for f in os.listdir(d) if f != 'SHA256SUMS')
    write(d, 'SHA256SUMS', ''.join(f'{sha(open(os.path.join(d, f), "rb").read())}  {f}\n' for f in fs))
print(json.dumps({'commit': FULL, 'paginas': old, 'zip': ZN}, ensure_ascii=False))
