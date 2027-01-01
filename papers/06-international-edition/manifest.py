#!/usr/bin/env python3
"""Write pdf/MANIFEST.json, pdf/MANIFEST.md and pdf/SHA256SUMS for the PDFs of the edition."""
import hashlib, json, os, re, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
PDF = os.path.join(HERE, 'pdf')
data = open(os.path.join(HERE, 'generated', 'data.tex')).read()
pin = re.search(r'\\newcommand\{\\pinfull\}\{(\w+)\}', data).group(1)
TITLES = {'vol01-invitation': 'Institutional invitation', 'vol02-foundations': 'Mathematical foundations',
          'vol03-operators': 'Operators and number classes', 'vol04-geometry': 'Multidimensional geometry',
          'vol05-seven-problems': 'Seven mathematical problems', 'vol06-evidence': 'Evidence and reproducibility',
          'vol07-human-ai': 'Collaboration between humans and AI', 'vol08-school': 'International research school',
          'vol09-earth-ocean-moon': 'Earth–Ocean–Moon', 'vol10-funding': 'Funding and development',
          'presentation': 'Executive presentation'}
rows = []
for stem, title in TITLES.items():
    f = os.path.join(PDF, stem + '.pdf')
    b = open(f, 'rb').read()
    pages = int(re.search(r'Pages:\s+(\d+)', subprocess.run(['pdfinfo', f], capture_output=True, text=True).stdout).group(1))
    rows.append({'arquivo': stem + '.pdf', 'titulo': title, 'paginas': pages, 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()})
man = {'schema': 'mcore.edicao-internacional.v1', 'autor': 'Tiago FAGLIARI', 'idioma': 'en', 'commit_fontes': pin,
       'gerado_por': 'papers/06-international-edition (gen_data.py, *.tex, manifest.py)',
       'nota': 'Edição editorial gerada do repositório; nenhum PDF é certificado de prova. Fechamento clássico 0/7.',
       'total_pdfs': len(rows), 'total_paginas': sum(r['paginas'] for r in rows), 'arquivos': rows}
json.dump(man, open(os.path.join(PDF, 'MANIFEST.json'), 'w'), ensure_ascii=False, indent=1)
open(os.path.join(PDF, 'SHA256SUMS'), 'w').write(''.join('%s  %s\n' % (r['sha256'], r['arquivo']) for r in rows))
md = ['# Manifest — English international edition', '', 'Sources: commit `%s`. %d PDFs, %d pages.' % (pin[:7], len(rows), man['total_paginas']), '',
      '| File | Title | Pages | SHA-256 |', '|---|---|---|---|']
md += ['| `%s` | %s | %d | `%s` |' % (r['arquivo'], r['titulo'], r['paginas'], r['sha256']) for r in rows]
open(os.path.join(PDF, 'MANIFEST.md'), 'w').write('\n'.join(md) + '\n')
print(json.dumps({'pdfs': len(rows), 'pages': man['total_paginas']}))
