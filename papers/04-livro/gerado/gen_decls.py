#!/usr/bin/env python3
"""Gerador do Apêndice A do livro do M-Core.

Uso (a partir de papers/04-livro):
  python3 gerado/gen_decls.py scan      # localiza cada \\D{...} no código e grava modulos.txt e os .lean
  python3 gerado/gen_decls.py run       # roda `lake env lean` em cada arquivo de axiomas (precisa do build)
  python3 gerado/gen_decls.py tex       # gera apendice-declaracoes.tex e proveniencia.tex

O gerador falha (código 1) se uma declaração do ATK/MCore citada no texto não existir no código.
"""
import json
import os
import re
import subprocess
import sys
from pathlib import Path

LIVRO = Path(__file__).resolve().parent.parent
REPO = LIVRO.parent.parent
KERNEL = REPO / "atk-kernel"
GER = LIVRO / "gerado"
AXDIR = GER / "axiomas"
STD = {"propext", "Classical.choice", "Quot.sound"}

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque)\s+([^\s:({\[]+)")


def cited_names():
    names = []
    for f in sorted((LIVRO / "cap").glob("*.tex")):
        for m in re.finditer(r"\\D\{([^}]*)\}", f.read_text(encoding="utf-8")):
            if m.group(1) not in names:
                names.append(m.group(1))
    return names


def index_source():
    """nome completo -> (arquivo relativo, linha, tipo)."""
    idx = {}
    for f in sorted((KERNEL / "ATK").rglob("*.lean")):
        stack = []
        for i, line in enumerate(f.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
            s = line.strip()
            m = re.match(r"namespace\s+(\S+)", s)
            if m:
                stack.append(("ns", m.group(1)))
                continue
            m = re.match(r"section\b\s*(\S*)", s)
            if m:
                stack.append(("sec", m.group(1)))
                continue
            m = re.match(r"end\b\s*(\S*)$", s)
            if m and stack:
                stack.pop()
                continue
            m = DECL_RE.match(line)
            if m:
                kind, name = m.group(1), m.group(2)
                ns = ".".join(n for k, n in stack if k == "ns")
                full = name[1:] if name.startswith("_root_.") else (f"{ns}.{name}" if ns else name)
                full = full.replace("_root_.", "")
                rel = f.relative_to(REPO).as_posix()
                idx.setdefault(full, (rel, i, kind))
    return idx


def module_of(rel):
    p = Path(rel).relative_to("atk-kernel")
    return ".".join(p.with_suffix("").parts)


def scan():
    idx = index_source()
    rows, missing = [], []
    for n in cited_names():
        if n.startswith(("ATK.", "MCore.")):
            if n in idx:
                rel, line, kind = idx[n]
                rows.append({"nome": n, "arquivo": rel, "linha": line, "tipo": kind,
                             "modulo": module_of(rel)})
            elif (KERNEL / (n.replace(".", "/") + ".lean")).exists():
                rows.append({"nome": n, "arquivo": "atk-kernel/" + n.replace(".", "/") + ".lean",
                             "linha": 1, "tipo": "module", "modulo": n})
            else:
                missing.append(n)
        else:
            rows.append({"nome": n, "arquivo": "", "linha": 0, "tipo": "externo", "modulo": ""})
    if missing:
        print("DECLARAÇÕES NÃO ENCONTRADAS:", *missing, sep="\n  ")
        sys.exit(1)
    (GER / "declaracoes.json").write_text(json.dumps(rows, ensure_ascii=False, indent=1))
    mods = sorted({r["modulo"] for r in rows if r["tipo"] not in ("module", "externo")})
    (GER / "modulos.txt").write_text("\n".join(mods) + "\n")
    AXDIR.mkdir(exist_ok=True)
    for old in AXDIR.glob("*.lean"):
        old.unlink()
    by_mod = {}
    for r in rows:
        if r["tipo"] not in ("module", "externo"):
            by_mod.setdefault(r["modulo"], []).append(r["nome"])
    for mod, ns in by_mod.items():
        body = f"import {mod}\n" + "".join(f"#print axioms {n}\n" for n in ns)
        (AXDIR / (mod.replace(".", "_") + ".lean")).write_text(body)
    print(f"{len(rows)} nomes citados, {len(mods)} módulos, {sum(map(len, by_mod.values()))} #print axioms")


def run():
    out = {}
    env = dict(os.environ)
    for f in sorted(AXDIR.glob("*.lean")):
        p = subprocess.run(["lake", "env", "lean", str(f)], cwd=KERNEL, capture_output=True,
                           text=True, env=env)
        out[f.stem] = {"rc": p.returncode, "saida": p.stdout + p.stderr}
        print(f.stem, "rc", p.returncode, flush=True)
    (GER / "axiomas.json").write_text(json.dumps(out, ensure_ascii=False, indent=1))


def tex_escape(s):
    return s.replace("\\", "/").replace("_", r"\_").replace("&", r"\&").replace("#", r"\#")


def tex():
    rows = json.loads((GER / "declaracoes.json").read_text())
    ax = json.loads((GER / "axiomas.json").read_text()) if (GER / "axiomas.json").exists() else {}
    res = {}
    for mod, r in ax.items():
        for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", r["saida"]):
            res[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
        for m in re.finditer(r"'([^']+)' does not depend on any axioms", r["saida"]):
            res[m.group(1)] = []
    commit = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=REPO, capture_output=True,
                            text=True).stdout.strip()
    base = subprocess.run(["git", "merge-base", "HEAD", "origin/main"], cwd=REPO, capture_output=True,
                          text=True).stdout.strip()[:7] or commit
    lines = [r"\chapter{Declarações citadas: arquivo, axiomas e estado}", r"\label{ap:declaracoes}", "",
             "Tabela gerada por \\F{papers/04-livro/gerado/gen_decls.py} a partir do texto. "
             "Coluna \\emph{Axiomas}: saída de \\texttt{\\#print axioms} no build local; "
             "``padrão'' significa $\\subseteq\\{$\\texttt{propext}, \\texttt{Classical.choice}, "
             "\\texttt{Quot.sound}$\\}$. \\emph{Estado}: \\st{VERIFIED} para teoremas aceitos com axiomas "
             "padrão; \\st{DEF} para definições e estruturas aceitas pelo kernel; "
             "\\st{VERIFICATION_REQUIRED} quando o build local não chegou à declaração. "
             "Nomes da Mathlib e do núcleo do Lean citados no texto não entram na tabela.", "",
             r"{\small", r"\begin{longtable}{@{}p{5.9cm}p{4.3cm}p{1.3cm}p{3.6cm}@{}}", r"\toprule",
             r"Declaração & Arquivo:linha & Axiomas & Estado\\", r"\midrule", r"\endhead"]
    cont = {"VERIFIED": 0, "DEF": 0, "VERIFICATION_REQUIRED": 0, "NAO_PADRAO": 0}
    for r in sorted(rows, key=lambda r: r["nome"]):
        if r["tipo"] == "externo":
            continue
        loc = f"\\F{{{r['arquivo'].replace('atk-kernel/', '')}}}:{r['linha']}"
        if r["tipo"] == "module":
            lines.append(f"\\D{{{r['nome']}}} (módulo) & {loc} & --- & --- \\\\")
            continue
        a = res.get(r["nome"])
        if a is None:
            axs, est = "---", "VERIFICATION_REQUIRED"
        else:
            extra = [x for x in a if x not in STD]
            axs = "padrão" if not extra else ", ".join(tex_escape(x) for x in extra)
            if extra:
                est = "NAO_PADRAO"
            else:
                est = "VERIFIED" if r["tipo"] in ("theorem", "lemma") else "DEF"
        cont[est] += 1
        lines.append(f"\\D{{{r['nome']}}} & {loc} & {axs} & \\st{{{est.replace('_', '_')}}} \\\\")
    lines += [r"\bottomrule", r"\end{longtable}", "}", "",
              f"Resumo: {cont['VERIFIED']} teoremas \\st{{VERIFIED}}, {cont['DEF']} definições "
              f"aceitas, {cont['VERIFICATION_REQUIRED']} em \\st{{VERIFICATION_REQUIRED}}, "
              f"{cont['NAO_PADRAO']} com axioma fora do padrão."]
    (GER / "apendice-declaracoes.tex").write_text("\n".join(lines) + "\n", encoding="utf-8")
    (GER / "proveniencia.tex").write_text(
        f"\\newcommand{{\\livrocommit}}{{{base}}}\n\\newcommand{{\\livrodata}}{{22 de dezembro de 2026}}\n")
    print(cont)


if __name__ == "__main__":
    {"scan": scan, "run": run, "tex": tex}[sys.argv[1]]()
