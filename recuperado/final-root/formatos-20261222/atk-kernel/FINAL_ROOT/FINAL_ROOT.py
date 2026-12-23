#!/usr/bin/env python3
"""FINAL_ROOT.py — gerador, verificador e instrumento de investigação do pacote FINAL_ROOT.

Uma única matemática, vários formatos. A autoridade é `FINAL_ROOT.lean` e os módulos Lean que ele
importa; este script lê essas fontes canônicas (e o registro do ecossistema) e escreve os formatos
derivados. Nenhum formato derivado substitui um termo Lean.

Fontes canônicas lidas (caminhos relativos à raiz do repositório):
  atk-kernel/FINAL_ROOT/FINAL_ROOT.lean       definição terminal, composições, #print axioms
  atk-kernel/ATK/*.lean                       cadeia (FinalRootSpec, ClosedMathReal, ConcreteProofGraph…)
  atk-kernel/lakefile.toml, lake-manifest.json, lean-toolchain
  atk-kernel/mcnf/convergencia.py             campo ↔ obrigação do registro (critério FINAL_ROOT_real)
  atk-kernel/audits/auditoria_axiomas.tsv     auditoria de axiomas anterior (kernel)
  registro/GLOBAL_STATE.json                  estado sincronizado do Railway
  FINAL_ROOT/*.json                           registros OBL, SIG, CERT, WIT, LAW, COND, DEF

Formatos escritos em atk-kernel/FINAL_ROOT/:
  FINAL_ROOT.json, .dependencies.json, .witnesses.json, .axioms.json, .certificate.json,
  .provenance.json  (adendos: as chaves que já existiam ficam intactas)
  FINAL_ROOT.dot, .smt2, .toml, .yaml, .tex, .md, .sha256   (gerados)
  FINAL_ROOT.pdf                                            (xelatex sobre o .tex)

Não escreve FINAL_ROOT.olean, .ilean nem .build.log: esses só existem depois de `lake build FINAL_ROOT`
(ver FINAL_ROOT.yaml). Com um log real, `observe` preenche a auditoria observada de axiomas.

Uso:
  python3 FINAL_ROOT.py generate     # escreve os formatos derivados (sem PDF)
  python3 FINAL_ROOT.py pdf          # dot -Tpdf + xelatex → FINAL_ROOT.pdf
  python3 FINAL_ROOT.py sha256       # reescreve FINAL_ROOT.sha256
  python3 FINAL_ROOT.py all          # generate + pdf + sha256
  python3 FINAL_ROOT.py check        # regenera em memória e compara; avalia o .smt2; confere nomes
  python3 FINAL_ROOT.py observe LOG  # lê um log de `lake build`/`lake env lean` e grava os axiomas observados
  python3 FINAL_ROOT.py estado       # imprime o estado calculado (k/14, resíduo)
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

PKG = Path(__file__).resolve().parent
KERNEL = PKG.parent
REPO = KERNEL.parent
REPO_SLUG = "ShantiDraconis/M-Core"
GITHUB = f"https://github.com/{REPO_SLUG}"

#: Commit do main usado para o inventário "o que já existia" (22/12/2026 23:32Z).
BASE_INVENTARIO = "33c210bd10b77c699a873ed12af589e528050713"

ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
FORBIDDEN_TOKENS = ["sorry", "admit", "axiom", "native_decide"]

CHAIN = {
    "pacote": "atk-kernel/FINAL_ROOT/FINAL_ROOT.lean",
    "spec": "atk-kernel/ATK/FinalRootSpec.lean",
    "closed_math_real": "atk-kernel/ATK/ClosedMathReal.lean",
    "proof_graph": "atk-kernel/ATK/ConcreteProofGraph.lean",
    "final_root": "atk-kernel/ATK/FinalRoot.lean",
    "termos": "atk-kernel/ATK/Termos.lean",
    "consolidated": "atk-kernel/ATK/ConsolidatedProof.lean",
    "ns_criterio": "atk-kernel/ATK/NSCriterio.lean",
    "mordell_weil": "atk-kernel/ATK/MordellWeilGeral.lean",
    "ligacao_bsd": "atk-kernel/ATK/LigacaoBSD.lean",
    "bsd_continuation": "atk-kernel/ATK/BSDContinuationBound.lean",
}
LAKE = {
    "lakefile": "atk-kernel/lakefile.toml",
    "manifest": "atk-kernel/lake-manifest.json",
    "toolchain": "atk-kernel/lean-toolchain",
}
FRONTEIRA_DN = "atk-kernel/FINAL_ROOT/FronteiraDN.lean"
DN_CSV = "atk-kernel/numerics/dn_N1500_prec45.csv"
REGISTRO = "registro/GLOBAL_STATE.json"
CONVERGENCIA = "atk-kernel/mcnf/convergencia.py"
AXIOM_TSV = "atk-kernel/audits/auditoria_axiomas.tsv"
LOCAL_AUDIT = "registro/LOCAL_KERNEL_AUDIT_20261222.txt"
RAILWAY_EVIDENCE = "registro/RAILWAY_KERNEL_EVIDENCE.json"
RECORDS_DIR = "FINAL_ROOT"

#: Arquivos que este gerador escreve (o PDF é binário e fica fora da comparação textual do check).
GENERATED_TEXT = ["FINAL_ROOT.json", "FINAL_ROOT.dependencies.json", "FINAL_ROOT.witnesses.json",
                  "FINAL_ROOT.axioms.json", "FINAL_ROOT.certificate.json", "FINAL_ROOT.provenance.json",
                  "FINAL_ROOT.dot", "FINAL_ROOT.smt2", "FINAL_ROOT.toml", "FINAL_ROOT.yaml",
                  "FINAL_ROOT.tex", "FINAL_ROOT.md"]

#: As 22 entradas da arquitetura proposta. "existia" é o estado em BASE_INVENTARIO.
FORMATOS = [
    # (arquivo, grupo, finalidade, caminho, existia_em_BASE, papel)
    ("FINAL_ROOT.lean", "fundamental", "Definição terminal, habitantes de campo, cadeia e auditoria de axiomas",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.lean", False, "FONTE_CANONICA"),
    ("FINAL_ROOT.json", "fundamental", "Índice universal bidirecional",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.json", True, "ADENDO_GERADO"),
    ("FINAL_ROOT.tex", "fundamental", "Texto científico da cadeia demonstrativa",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.tex", False, "GERADO"),
    ("FINAL_ROOT.pdf", "fundamental", "Publicação (compilada do .tex)",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.pdf", False, "COMPILADO_DO_TEX"),
    ("FINAL_ROOT.py", "fundamental", "Gerador, verificador e operadores de investigação",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.py", False, "FONTE_FERRAMENTA"),
    ("FINAL_ROOT.smt2", "fundamental", "Esqueleto proposicional: satisfatibilidade e refutação",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.smt2", False, "GERADO"),
    ("FINAL_ROOT.toml", "fundamental", "Parâmetros e configuração de execução",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.toml", False, "GERADO"),
    ("FINAL_ROOT.yaml", "fundamental", "Orquestração dos processos",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.yaml", False, "GERADO"),
    ("FINAL_ROOT.dot", "fundamental", "Grafo de dependências demonstrativas",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.dot", False, "GERADO"),
    ("FINAL_ROOT.md", "fundamental", "Documentação matemática e operacional",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.md", False, "GERADO"),
    ("FINAL_ROOT.olean", "validacao", "Artefato compilado pelo Lean",
     ".lake/build/lib/lean/FINAL_ROOT/FINAL_ROOT.olean", False, "REQUER_LAKE_BUILD"),
    ("FINAL_ROOT.ilean", "validacao", "Informações de elaboração",
     ".lake/build/lib/lean/FINAL_ROOT/FINAL_ROOT.ilean", False, "REQUER_LAKE_BUILD"),
    ("FINAL_ROOT.build.log", "validacao", "Evidências de compilação",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.build.log", False, "REQUER_LAKE_BUILD"),
    ("FINAL_ROOT.axioms.json", "validacao", "Auditoria transitiva de axiomas",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.axioms.json", True, "ADENDO_GERADO"),
    ("FINAL_ROOT.certificate.json", "validacao", "Certificação fundamentada em evidências",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.certificate.json", True, "ADENDO_GERADO"),
    ("FINAL_ROOT.dependencies.json", "validacao", "Dependências diretas e transitivas",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.dependencies.json", True, "ADENDO_GERADO"),
    ("FINAL_ROOT.witnesses.json", "validacao", "Registro dos habitantes",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.witnesses.json", True, "ADENDO_GERADO"),
    ("FINAL_ROOT.sha256", "validacao", "Integridade criptográfica",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.sha256", False, "GERADO"),
    ("FINAL_ROOT.provenance.json", "validacao", "Origem, autoria, commits e datas",
     "atk-kernel/FINAL_ROOT/FINAL_ROOT.provenance.json", True, "ADENDO_GERADO"),
    ("lakefile.toml", "validacao", "Alvo de compilação (lean_lib FINAL_ROOT)",
     "atk-kernel/lakefile.toml", True, "ADENDO_MANUAL"),
    ("lake-manifest.json", "validacao", "Dependências fixadas",
     "atk-kernel/lake-manifest.json", True, "INALTERADO"),
    ("lean-toolchain", "validacao", "Versão exata do Lean",
     "atk-kernel/lean-toolchain", True, "INALTERADO"),
    ("FronteiraDN.lean", "frente", "Fronteira de D_N (campo rh): provas incondicionais e reciprocidade",
     FRONTEIRA_DN, False, "FONTE_CANONICA"),
]

# ----------------------------------------------------------------------------------------------
# utilitários


def rp(path: str) -> Path:
    return REPO / path


def read(path: str) -> str:
    return rp(path).read_text(encoding="utf-8")


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def sha256_file(path: str) -> str:
    return sha256_bytes(rp(path).read_bytes())


def blob_sha(path: str) -> str:
    data = rp(path).read_bytes()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def git(*args: str) -> str | None:
    try:
        out = subprocess.run(["git", "-C", str(REPO), *args], capture_output=True, text=True, timeout=120)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return out.stdout.strip() if out.returncode == 0 else None


def last_commit(path: str) -> dict | None:
    """Último commit que tocou o arquivo, só se o arquivo não tem mudança local (link estável).

    Arquivos do próprio pacote e o lakefile (que ganhou o alvo FINAL_ROOT) não recebem link por commit:
    o commit que os grava não existe quando eles são gerados; ficam identificados por blob e SHA-256."""
    if path.startswith("atk-kernel/FINAL_ROOT/") or path == LAKE["lakefile"]:
        return None
    if git("status", "--porcelain", "--", path):
        return None
    line = git("log", "-1", "--format=%H%x09%an%x09%aI%x09%s", "--", path)
    if not line:
        return None
    h, autor, data, assunto = (line.split("\t") + ["", "", "", ""])[:4]
    return {"commit": h, "autor": autor, "data": data, "assunto": assunto}


def permalink(path: str, line: int | None = None) -> str | None:
    c = last_commit(path)
    if not c:
        return None
    return f"{GITHUB}/blob/{c['commit']}/{path}" + (f"#L{line}" if line else "")


def dump_json(obj) -> str:
    return json.dumps(obj, ensure_ascii=False, indent=2) + "\n"


def strip_lean_comments(src: str) -> str:
    """Remove comentários Lean (`--` e `/- … -/`, aninhados), preservando as quebras de linha."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1])
            i = j + 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


# ----------------------------------------------------------------------------------------------
# leitura do Lean

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|protected|private|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|alias|opaque)\s+([^\s:(\[{]+)")


def parse_lean(path: str) -> list[dict]:
    """Declarações de um arquivo Lean: tipo, nome completo, linha, assinatura e docstring."""
    raw = read(path)
    lines = raw.split("\n")
    code = strip_lean_comments(raw).split("\n")
    ns: list[str] = []
    decls = []
    doc_buf: list[str] = []
    in_doc = False
    for idx, (rl, cl) in enumerate(zip(lines, code), start=1):
        s = rl.strip()
        if s.startswith("/--"):
            in_doc = True
            doc_buf = [s[3:]]
            if s.endswith("-/") and len(s) > 4:
                in_doc = False
                doc_buf = [s[3:-2]]
            continue
        if in_doc:
            if s.endswith("-/"):
                doc_buf.append(s[:-2])
                in_doc = False
            else:
                doc_buf.append(s)
            continue
        c = cl.strip()
        m = re.match(r"^namespace\s+(\S+)", c)
        if m:
            ns.append(m.group(1))
            doc_buf = []
            continue
        m = re.match(r"^end\s+(\S+)", c)
        if m and ns and ns[-1] == m.group(1):
            ns.pop()
            continue
        m = DECL_RE.match(cl)
        if m and not cl.startswith(" "):
            kind, name = m.group(1), m.group(2)
            full = ".".join(ns + [name]) if not name.startswith("_root_.") else name[7:]
            # assinatura: do início até `:=` / `where` / `|` de nível superior
            sig_lines = []
            for j in range(idx - 1, min(idx + 40, len(code))):
                t = code[j]
                sig_lines.append(t.rstrip())
                joined = " ".join(x.strip() for x in sig_lines)
                if ":=" in joined or re.search(r"\swhere\b", joined) or (j > idx - 1 and t.strip().startswith("|")):
                    break
            sig = " ".join(x.strip() for x in sig_lines)
            sig = re.split(r"\s:=|\swhere\b", sig)[0].strip()
            decls.append({"kind": kind, "name": full, "file": path, "line": idx, "signature": sig,
                          "doc": " ".join(x.strip() for x in doc_buf).strip() or None})
            doc_buf = []
        elif c:
            doc_buf = [] if not c.startswith("#") else doc_buf
    return decls


def lean_imports(path: str) -> list[str]:
    return re.findall(r"^import\s+(\S+)", read(path), flags=re.M)


def module_path(mod: str) -> str | None:
    if mod.startswith("ATK.") or mod == "ATK":
        p = "atk-kernel/" + mod.replace(".", "/") + ".lean"
    elif mod.startswith("FINAL_ROOT."):
        p = "atk-kernel/" + mod.replace(".", "/") + ".lean"
    else:
        return None
    return p if rp(p).exists() else None


def import_closure(root_mod: str) -> dict:
    local, external, edges = {}, set(), []
    stack = [root_mod]
    while stack:
        m = stack.pop()
        if m in local:
            continue
        p = module_path(m)
        if p is None:
            external.add(m)
            continue
        local[m] = p
        for imp in lean_imports(p):
            edges.append((m, imp))
            if imp not in local:
                stack.append(imp)
    return {"local": dict(sorted(local.items())), "external": sorted(external), "edges": sorted(set(edges))}


def forbidden_hits(path: str) -> list[dict]:
    code = strip_lean_comments(read(path)).split("\n")
    hits = []
    for i, line in enumerate(code, start=1):
        for tok in FORBIDDEN_TOKENS:
            if re.search(rf"(?<![\w.']){tok}(?![\w'])", line):
                hits.append({"arquivo": path, "linha": i, "token": tok, "texto": line.strip()[:160]})
    return hits


def decl_index() -> dict[str, dict]:
    idx = {}
    paths = sorted(str(p.relative_to(REPO)) for p in (KERNEL / "ATK").rglob("*.lean"))
    paths.append(CHAIN["pacote"])
    for p in paths:
        try:
            for d in parse_lean(p):
                idx.setdefault(d["name"], d)
        except UnicodeDecodeError:
            continue
    return idx


# ----------------------------------------------------------------------------------------------
# modelo


def parse_endpoints() -> tuple[list[str], dict[str, str], int]:
    src = read(CHAIN["proof_graph"])
    m = re.search(r"inductive Endpoint\s*\n((?:\s*\|[^\n]*\n)+)", src)
    order = re.findall(r"\|\s*(\w+)", m.group(1))
    sm = re.search(r"def statement[^\n]*\n((?:\s*\|[^\n]*\n)+)", src)
    stmt = dict(re.findall(r"\|\s*\.(\w+)\s*=>\s*(.+)", sm.group(1)))
    line = src[:sm.start()].count("\n") + 1
    return order, {k: v.strip() for k, v in stmt.items()}, line


def parse_initial() -> list[str]:
    src = read(CHAIN["proof_graph"])
    m = re.search(r"def initial : Set Endpoint := \{([^}]*)\}", src)
    return re.findall(r"Endpoint\.(\w+)", m.group(1))


def parse_transports() -> list[dict]:
    src = read(CHAIN["proof_graph"])
    out = []
    for m in re.finditer(r"def (\w+) \(H : HModel\) \(Y : YModel\) : Transport[^\n]*\n"
                         r"\s*premises := \{([^}]*)\}\n\s*target := \.(\w+)\n\s*sound h := (\S+)", src):
        out.append({"regra": f"ATK.ConcreteProofGraph.{m.group(1)}",
                    "premissas": re.findall(r"Endpoint\.(\w+)", m.group(2)), "alvo": m.group(3),
                    "termo": m.group(4), "linha": src[:m.start()].count("\n") + 1})
    return out


def parse_lacunas_fields() -> dict[str, dict]:
    src = read(CHAIN["closed_math_real"]).split("\n")
    start = next(i for i, l in enumerate(src) if l.startswith("structure Lacunas"))
    fields, doc = {}, None
    for i in range(start + 1, len(src)):
        l = src[i]
        if not l.strip():
            break
        s = l.strip()
        if s.startswith("/--"):
            doc = s[3:].rstrip("-/").strip()
            continue
        m = re.match(r"^\s+(\w+) : (.+)$", l)
        if m:
            fields[m.group(1)] = {"tipo": m.group(2).strip(), "doc": doc, "linha": i + 1}
            doc = None
    return fields


def parse_field_terms() -> dict[str, dict]:
    src = read(CHAIN["pacote"])
    out = {}
    for m in re.finditer(r"^theorem (campo_\w+)(.*?):=[ \t]*\n\s*(\S+)", src, flags=re.S | re.M):
        campo = re.search(r"\.(\w+)\s*$", m.group(2).strip())
        if campo:
            out[campo.group(1)] = {"teorema_pacote": f"FINAL_ROOT.{m.group(1)}", "termo": m.group(3),
                                   "linha_pacote": src[:m.start()].count("\n") + 1}
    return out


def parse_convergencia_map() -> list[tuple[str | None, str]]:
    src = read(CONVERGENCIA)
    m = re.search(r"lacunas14 = \[(.*?)\]", src, flags=re.S)
    pairs = re.findall(r'\((?:"(\w+)"|None),\s*"(\w+)"\)', m.group(1))
    return [(a or None, b) for a, b in pairs]


def load_records() -> dict[str, dict]:
    recs = {}
    for p in sorted(rp(RECORDS_DIR).glob("*.json")):
        raw = p.read_text(encoding="utf-8")
        try:
            d = json.loads(raw)
        except ValueError:
            continue
        rid = (d.get("meta") or {}).get("id") or (d.get("identidade") or {}).get("id") or p.stem
        tipo = (d.get("meta") or {}).get("tipo") or (d.get("identidade") or {}).get("tipo")
        status = (d.get("meta") or {}).get("status")
        obl_refs = sorted(set(re.findall(r"OBL-\d\d", raw)))
        recs[rid] = {"id": rid, "path": f"{RECORDS_DIR}/{p.name}", "tipo": tipo, "status": status,
                     "obl_refs": obl_refs, "data": d}
    return recs


def axiom_tsv() -> dict[str, list[str]]:
    out = {}
    p = rp(AXIOM_TSV)
    if not p.exists():
        return out
    for line in p.read_text(encoding="utf-8").splitlines():
        parts = line.split("\t")
        if len(parts) >= 4 and parts[1] == "OK":
            out[parts[2]] = [x.strip() for x in parts[3].strip("[]").split(",") if x.strip()]
    return out


def print_axioms_targets() -> list[str]:
    return re.findall(r"^#print axioms (\S+)", read(CHAIN["pacote"]), flags=re.M)


def build_model() -> dict:
    order, stmt, stmt_line = parse_endpoints()
    initial = parse_initial()
    transports = parse_transports()
    lac = parse_lacunas_fields()
    terms = parse_field_terms()
    conv = parse_convergencia_map()
    gs = json.loads(read(REGISTRO))
    obr = gs.get("obrigacoes") or {}
    recs = load_records()
    idx = decl_index()
    tsv = axiom_tsv()

    # OBL-nn ↔ campo, pelo enunciado exato
    norm = lambda s: re.sub(r"\s+", " ", s or "").strip()
    obl_by_field = {}
    for rid, r in recs.items():
        if rid.startswith("OBL-"):
            enun = norm(((r["data"].get("obrigacao") or {}).get("enunciado_exato")))
            for f, s in stmt.items():
                if norm(s) == enun:
                    obl_by_field[f] = rid
    reg_by_field = {campo: ob for ob, campo in conv}

    campos = []
    for i, f in enumerate(order, start=1):
        obl = obl_by_field.get(f)
        num = obl.split("-")[1] if obl else None
        reg = reg_by_field.get(f)
        o = obr.get(reg) if reg else None
        term = terms.get(f)
        term_decl = idx.get(term["termo"]) if term else None
        linked = sorted(rid for rid, r in recs.items()
                        if obl and obl in r["obl_refs"] and rid != obl)
        campos.append({
            "ordem": i,
            "campo": f,
            "enunciado_lean": stmt[f],
            "campo_lacunas": {"tipo": lac.get(f, {}).get("tipo"), "doc": lac.get(f, {}).get("doc"),
                               "arquivo": CHAIN["closed_math_real"], "linha": lac.get(f, {}).get("linha")},
            "obrigacao_registro": reg or "sem_registro",
            "estado_registro": (o or {}).get("estado"),
            "vetor_registro": (o or {}).get("vetor"),
            "enunciado_registro": (o or {}).get("enunciado_lean"),
            "evidencia_kernel_registro": [
                {k: e.get(k) for k in ("teorema", "resultado_kernel", "axiomas", "arquivo")}
                for e in ((o or {}).get("evidencia_kernel") or [])],
            "registro_OBL": {"id": obl, "path": recs[obl]["path"], "status": recs[obl]["status"]} if obl else None,
            "registro_SIG": f"SIG-TERM-{num}" if num and f"SIG-TERM-{num}" in recs else None,
            "registro_CERT": f"CERT-TERM-{num}" if num and f"CERT-TERM-{num}" in recs else None,
            "registros_WIT": sorted(r for r in linked if r.startswith("WIT-")),
            "leis": sorted(r for r in linked if r.startswith("LAW-")),
            "rotas_condicionais": sorted(r for r in linked if r.startswith("COND-")),
            "outros_registros": sorted(r for r in linked if not r.startswith(("WIT-", "LAW-", "COND-", "SIG-", "CERT-"))),
            "no_conjunto_inicial": f in initial,
            "termo_kernel": ({"termo": term["termo"], "teorema_pacote": term["teorema_pacote"],
                              "linha_pacote": term["linha_pacote"],
                              "arquivo": term_decl["file"] if term_decl else None,
                              "linha": term_decl["line"] if term_decl else None,
                              "assinatura": term_decl["signature"] if term_decl else None,
                              "axiomas_tsv": tsv.get(term["termo"])} if term else None),
            "estado": "TERMO_NO_KERNEL" if term else "ABERTO",
        })

    conv_state = (gs.get("convergencia") or {})
    fr_real = conv_state.get("FINAL_ROOT_real") or {}
    residuo = [c["campo"] for c in campos if c["estado"] != "TERMO_NO_KERNEL"]
    com_termo = [c["campo"] for c in campos if c["estado"] == "TERMO_NO_KERNEL"]
    sem_reg_com_termo = [c["campo"] for c in campos if c["obrigacao_registro"] == "sem_registro"
                         and c["estado"] == "TERMO_NO_KERNEL"]

    closure = import_closure("FINAL_ROOT.FINAL_ROOT")
    chain_decl_names = [
        "ATK.FinalRootSpec.VerificationSpec", "ATK.FinalRootSpec.UniversalIndex", "ATK.FinalRootSpec.VERIFIED_INDEX",
        "ATK.FinalRootSpec.FINAL_ROOT", "ATK.FinalRootSpec.SReal", "ATK.FinalRootSpec.SClay",
        "ATK.FinalRootSpec.final_root_real_nonempty_iff", "ATK.FinalRootSpec.lacunas_de_final_root_real",
        "ATK.FinalRootSpec.alvo_de_final_root_real", "ATK.FinalRootSpec.final_root_nonempty_iff",
        "ATK.FinalRootSpec.produtores_de_final_root", "ATK.ClosedMathReal.Lacunas", "ATK.ClosedMathReal.NSReal",
        "ATK.ClosedMathReal.EnunciadosReais", "ATK.ClosedMathReal.ClosedMathRealAlvo",
        "ATK.ClosedMathReal.closedMath_real", "ATK.ClosedMathReal.enunciadosReais_de_lacunas",
        "ATK.ClosedMathReal.lacuna_rh_iff", "ATK.ClosedMathReal.lacuna_beal_iff", "ATK.ClosedMathReal.lacuna_pnp_iff",
        "ATK.ClosedMathReal.tres_lacunas_iff", "ATK.ClosedMathReal.sem_lacunas_se_refutado",
        "ATK.ConcreteProofGraph.Endpoint", "ATK.ConcreteProofGraph.statement", "ATK.ConcreteProofGraph.exact_fields_iff",
        "ATK.ConcreteProofGraph.initial", "ATK.ConcreteProofGraph.verified_initial",
        "ATK.ConcreteProofGraph.modularityRule", "ATK.ConcreteProofGraph.modularity_from_o7",
        "ATK.ConcreteProofGraph.closure_of_initial", "ATK.ConcreteProofGraph.not_empty_at_initial",
        "ATK.ConcreteProofGraph.compose_from_verified_coverage", "ATK.ConsolidatedProof.rigidCore",
        "ATK.ConsolidatedProof.deductiveClosure", "ATK.FinalRoot.PontesRestantes", "ATK.FinalRoot.Produtores",
        "ATK.FinalRoot.raiz_de_produtores", "ATK.FinalRoot.produtores_fieis_de_raiz", "ATK.FinalRoot.verde_fiel_iff",
        "ATK.FinalRoot.rotas_RH", "ATK.FinalRoot.rota_contracao_morta", "ATK.FinalRoot.ns_depende_do_modelo",
        "ATK.FinalRoot.pnp_depende_do_modelo", "ATK.NSCriterio.criterio", "ATK.MordellWeilGeral.mordellWeil",
        "ATK.LigacaoBSD.MordellWeil", "ATK.LigacaoBSD.Modularidade", "ATK.BSDContinuationBound.modularidade_of_refined",
    ]
    pkg_decls = [d for d in parse_lean(CHAIN["pacote"])]
    chain_decls = []
    for n in chain_decl_names:
        d = idx.get(n)
        chain_decls.append({"nome": n, "encontrado": d is not None,
                            **({"tipo_decl": d["kind"], "arquivo": d["file"], "linha": d["line"],
                                "assinatura": d["signature"], "doc": d["doc"],
                                "link": permalink(d["file"], d["line"]),
                                "axiomas_tsv": tsv.get(n)} if d else {})})

    # nomes ATK citados no FINAL_ROOT.lean que não aparecem no índice (verificação prévia ao build)
    code = strip_lean_comments(read(CHAIN["pacote"]))
    cited = sorted(set(re.findall(r"\bATK(?:\.[A-Za-z_][\w']*)+", code)))
    namespaces = {".".join(n.split(".")[:k]) for n in idx for k in range(1, len(n.split(".")))}
    unresolved = [c for c in cited if c not in idx and c not in namespaces]

    laws = sorted(rid for rid in recs if rid.startswith("LAW-"))
    law_families = {}
    for rid in laws:
        fam = re.sub(r"-\d+$", "", rid)
        law_families.setdefault(fam, []).append(rid)

    return {
        "order": order, "statement_line": stmt_line, "initial": initial, "transports": transports,
        "campos": campos, "residuo": residuo, "com_termo": com_termo,
        "divergencia_registro": sem_reg_com_termo,
        "registro": {"atualizado": gs.get("atualizado"), "auditor_kernel": gs.get("auditor_kernel"),
                     "FINAL_ROOT_real": fr_real,
                     "CLOSED_MATH": conv_state.get("CLOSED_MATH"), "OPEN_MATH": conv_state.get("OPEN_MATH"),
                     "observado_em": conv_state.get("observado_em")},
        "closure": closure, "chain_decls": chain_decls, "pkg_decls": pkg_decls,
        "print_axioms": print_axioms_targets(), "unresolved": unresolved,
        "forbidden_pkg": forbidden_hits(CHAIN["pacote"]),
        "forbidden_closure": [h for m, p in closure["local"].items() for h in forbidden_hits(p)],
        "records": {rid: {k: r[k] for k in ("id", "path", "tipo", "status", "obl_refs")} for rid, r in recs.items()},
        "law_families": law_families,
        "conds": sorted(rid for rid in recs if rid.startswith("COND-")),
        "tsv": tsv,
        "dn": fronteira_dn(idx),
    } | enrich(campos, recs, obr, idx, cited, closure)


# ----------------------------------------------------------------------------------------------
# fronteira de D_N (campo rh): declarações do kernel e números do repositório


def fronteira_dn(idx: dict) -> dict:
    """Lê FronteiraDN.lean e o CSV de D_N (numerics/run_dn.py, 45 dígitos) e calcula as grandezas
    da fronteira recíproca. Cálculo de ponto flutuante de alta precisão, sem certificação intervalar."""
    import csv
    out = {"modulo": "FINAL_ROOT.FronteiraDN", "arquivo": FRONTEIRA_DN, "alvo_lake": "FINAL_ROOT_DN"}
    decls = parse_lean(FRONTEIRA_DN) if rp(FRONTEIRA_DN).exists() else []
    src = read(FRONTEIRA_DN) if rp(FRONTEIRA_DN).exists() else ""
    alvos = dict(re.findall(r"^alias\s+(\S+)\s*:=\s*(\S+)", src, flags=re.M))
    alvos.update(re.findall(r"^abbrev\s+(\S+)\s*:\s*Prop\s*:=\s*(\S+)", src, flags=re.M))
    lista = []
    for d in decls:
        alvo = alvos.get(d["name"].split(".")[-1])
        t = idx.get(alvo) if alvo else None
        lista.append({"nome": d["name"], "tipo": d["kind"], "linha": d["line"], "doc": d["doc"],
                      "alvo": alvo, "alvo_arquivo": t["file"] if t else None, "alvo_linha": t["line"] if t else None,
                      "alvo_assinatura": t["signature"] if t else (d["signature"] if d["kind"] == "theorem" else None),
                      "link": permalink(t["file"], t["line"]) if t else None,
                      "novo": d["kind"] == "theorem"})
    out["declaracoes"] = lista
    code = strip_lean_comments(src)
    cited = sorted(set(re.findall(r"\bATK(?:\.[A-Za-z_][\w']*)+", code)))
    namespaces = {".".join(n.split(".")[:k]) for n in idx for k in range(1, len(n.split(".")))}
    clo = import_closure("FINAL_ROOT.FronteiraDN") if src else {"local": {}}
    files = set(clo["local"].values())
    out["nomes_nao_encontrados"] = [c for c in cited if c not in idx and c not in namespaces]
    out["nomes_fora_do_fecho"] = [c for c in cited if c in idx and idx[c]["file"] not in files]
    out["fecho_modulos"] = len(clo["local"])
    out["tokens_proibidos"] = forbidden_hits(FRONTEIRA_DN) if src else []
    out["print_axioms"] = re.findall(r"^#print axioms (\S+)", src, flags=re.M)
    if not rp(DN_CSV).exists():
        return out
    try:
        import mpmath
    except ImportError:
        out["numerica"] = {"estado": "mpmath ausente"}
        return out
    mpmath.mp.dps = 50
    rows = list(csv.DictReader(open(rp(DN_CSV), encoding="utf-8")))
    D = {int(r["N"]): mpmath.mpf(r["D_N"]) for r in rows}
    S = {int(r["N"]): mpmath.mpf(r["schur_s_N"]) for r in rows}
    nmax = max(D)
    D[0] = mpmath.mpf(1)
    g, L = mpmath.euler, mpmath.log(2 * mpmath.pi)
    f = lambda x, n=20: mpmath.nstr(x, n)
    d1 = 1 - (1 - g) ** 2 / (L - g)
    d1_01 = 1 - (1 - g) ** 2 / (L - g - 1)
    c0 = 2 + g - mpmath.log(4 * mpmath.pi)
    sel = [n for n in (1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, nmax) if n in D]
    tabela = [{"N": n, "D_N": f(D[n]), "T_N": f(1 / D[n], 12), "Phi_N": f(mpmath.log(D[1] / D[n]), 12),
               "captura": f(1 - D[n], 12), "D_N_ln_N_mais_2": f(D[n] * mpmath.log(n + 2), 10)} for n in sel]
    kmax = int(mpmath.floor(mpmath.log(nmax, 2)))
    diad = []
    soma_b = mpmath.mpf(0)
    for k in range(kmax + 1):
        E = D[2 ** k]
        row = {"k": k, "N": 2 ** k, "E_k": f(E), "soma_beta_ate_k": f(soma_b, 12),
               "ln_E0_sobre_Ek": f(mpmath.log(D[1] / E), 12)}
        if 2 ** (k + 1) in D:
            b = 1 - D[2 ** (k + 1)] / E
            row.update({"beta_k": f(b, 12), "k_mais_2_vezes_beta": f((k + 2) * b, 8),
                        "menos_ln_1_menos_beta": f(-mpmath.log(1 - b), 12)})
            soma_b += b
        diad.append(row)
    rel = [1 - D[n + 1] / D[n] for n in range(0, nmax)]
    harm_ok = [n for n in range(0, nmax) if rel[n] >= mpmath.mpf(1) / (n + 2)]
    u2_1 = S[1] * (1 - D[1])
    soma_u2s = sum((D[n - 1] - D[n]) for n in range(2, nmax + 1))
    kb = [(r["k"], mpmath.mpf(r["k_mais_2_vezes_beta"])) for r in diad if "k_mais_2_vezes_beta" in r]
    out["numerica"] = {
        "fonte": DN_CSV, "gerador_original": "atk-kernel/numerics/run_dn.py (nb_gram.residuals; Decimal, 45 dígitos)",
        "N_max": nmax, "precisao_de_trabalho_digitos": 50,
        "certificacao": "ponto flutuante de alta precisão; sem intervalo certificado; não decide o limite (ATK.ContracaoDN.amostra_finita_nao_decide)",
        "D1_forma_fechada": f(d1, 30), "D1_csv": f(D[1], 30), "D1_diferenca": mpmath.nstr(abs(D[1] - d1), 3),
        "D1_normalizacao_0_1_nao_e_DN": f(d1_01, 20),
        "G11_csv": f(S[1], 25), "G11_log2pi_menos_gamma": f(L - g, 25), "G11_diferenca": mpmath.nstr(abs(S[1] - (L - g)), 3),
        "u1_quadrado": f(u2_1, 25), "um_menos_gamma_quadrado": f((1 - g) ** 2, 25), "u1_diferenca": mpmath.nstr(abs(u2_1 - (1 - g) ** 2), 3),
        "violacoes_de_monotonia": sum(1 for n in range(1, nmax) if D[n + 1] > D[n]),
        "pivo_schur_minimo": f(min(S.values()), 10), "pivos_positivos": all(x > 0 for x in S.values()),
        "tabela": tabela, "diadica": diad,
        "soma_u2_sobre_s_de_2_a_Nmax": f(soma_u2s, 20), "alvo_soma_infinita_D1": f(D[1], 20),
        "falta_para_o_alvo_D_Nmax": f(D[nmax], 20),
        "minorante_harmonica_por_passo": {"hipotese": "1/(n+2) ≤ 1 − D_{n+1}/D_n para todo n (from_minorant com a_n = 1/(n+2))",
                                          "vale_em": len(harm_ok), "de": nmax, "primeira_falha_n": next((n for n in range(nmax) if n not in set(harm_ok)), None)},
        "minorante_diadica": {"quantidade": "(k+2)·β_k", "minimo": f(min(v for _, v in kb), 8) if kb else None,
                              "maximo": f(max(v for _, v in kb), 8) if kb else None, "k_ate": kb[-1][0] if kb else None,
                              "leitura": "compatível com β_k ≥ c/(k+2), c≈1, nos dados finitos; com c = 1 equivale a D_{2^m} ≤ D_1/(m+1), a forma diádica da cota logarítmica O1 (aberta)"},
        "constante_2_mais_gamma_menos_ln_4pi": f(c0, 15),
        "D_Nmax_ln_Nmax_mais_2": f(D[nmax] * mpmath.log(nmax + 2), 10),
    }
    # teste das propostas "expansão em potências de 1/x" e "sistema bilateral" contra os dados
    def lsq(Ns, basis):
        A = mpmath.matrix([[b(n) for b in basis] for n in Ns])
        y = mpmath.matrix([D[n] for n in Ns])
        c = mpmath.lu_solve(A.T * A, A.T * y)
        err = max(abs(D[n] - sum(c[i] * basis[i](n) for i in range(len(basis)))) for n in Ns)
        return c, err
    pot = [lambda n: mpmath.mpf(1), lambda n: 1 / mpmath.mpf(n), lambda n: 1 / mpmath.mpf(n) ** 2]
    lg = [lambda n: 1 / mpmath.log(n), lambda n: 1 / mpmath.log(n) ** 2]
    faixa = list(range(200, nmax + 1, 10))
    cA, eA = lsq(faixa, pot)
    cB, eB = lsq(faixa, lg)
    cA2, _ = lsq(list(range(200, 801, 10)), pot)
    cB2, _ = lsq(list(range(200, 801, 10)), lg)
    predA = sum(cA2[i] * pot[i](nmax) for i in range(3))
    predB = sum(cB2[i] * lg[i](nmax) for i in range(2))
    amostras = [n for n in (10, 50, 100, 200, 500, 1000, nmax - 1) if n + 1 in D]
    out["teste_de_propostas_externas"] = {
        "ansatz": "D(x) = c₀ + c₁/x + c₂/x² + … e o sistema lim[D(t²) − t²D'(t²)] = 0, lim[D(t⁻²) − t⁻²D'(t⁻²)] = 0",
        "kernel": ["ATK.ZeroClasses.BDSemPotencia.DN_sem_potencia: D_N não é O(N^{−δ}) para δ > 0 (sem hipótese)",
                   "FINAL_ROOT.FronteiraDN.sem_expansao_em_potencias: não existe C com D_N ≤ C/N para todo N ≥ 1"],
        "conclusao_formal": "com c₀ = 0 a expansão daria D_N = O(1/N), excluído pelo kernel; com c₀ > 0, D_N → c₀ > 0 e RH falharia pela ponte. A expansão em potências de 1/x não é compatível com D_N → 0.",
        "amostras": [{"N": n, "D_N": f(D[n], 10), "N_vezes_D_N": f(n * D[n], 8), "D_N_ln_N": f(D[n] * mpmath.log(n), 8),
                      "N_vezes_D_N_menos_D_N_mais_1": f(n * (D[n] - D[n + 1]), 8),
                      "R_N_discreto": f(D[n] + n * (D[n] - D[n + 1]), 8)} for n in amostras],
        "ajuste_potencias_200_a_Nmax": {"c0": f(cA[0], 8), "c1": f(cA[1], 8), "c2": f(cA[2], 8), "erro_max": mpmath.nstr(eA, 3)},
        "ajuste_log_200_a_Nmax": {"a": f(cB[0], 8), "b": f(cB[1], 8), "erro_max": mpmath.nstr(eB, 3)},
        "extrapolacao_de_200_800_para_Nmax": {"real": f(D[nmax], 10), "potencias": f(predA, 10), "log": f(predB, 10)},
        "leitura_numerica": "os dois ajustes têm erro máximo da mesma ordem neste intervalo; os dados finitos não discriminam (amostra_finita_nao_decide). N·D_N cresce sem parar e D_N·ln N fica perto de 0,046; os incrementos N(D_N − D_{N+1}) oscilam, então a derivada de uma extensão diferenciável não é determinada pelos dados.",
        "sistema_bilateral": ["primeira equação: para extensão com x·D'(x) → 0 equivale a D → 0 (reescrita da obrigação aberta)",
                              "segunda equação: D só existe para N ≥ 0 (D₀ = 1); qualquer extensão contínua em 0 dá limite D(0) = 1 ≠ 0, então ela é falsa"],
        "algebra_de_zeros_e_infinitos": "t^{−a}·t^{b} = t^{b−a}, derivadas de t^{±a} e (1 − x d/dx)x^{−j} = (j+1)x^{−j}: corretas, elementares, sem efeito sobre D_N",
        "lhopital_de_potencias": "d^k t^a / d^k t^b = a!(b−k)!/(b!(a−k)!) · t^{a−b}: correto; o expoente a − b é invariante; não toca D_N",
        "residuo_reindexado": "R_r(t) = D_{⌊t^r⌋} → D_∞ e 0 ≤ R_8 ≤ R_4 ≤ R_2 ≤ R_1 ≤ 1 (t ≥ 1): corretos; a soma telescópica entre escalas = D_{⌊t⌋} − D_∞ exige t > 1 (com t = 1 todos os termos são D_1 e a soma é 0)",
        "rota_multiescala": "∑ α_k = +∞ ⇒ D_∞ = 0 é a captura divergente já no kernel; a forma uniforme D_{N²} ≤ q·D_N está em ATK.ContracaoMultiescala (q < 1 ⇒ RH; piso log ⇒ q ≥ 1/2) e continua aberta",
        "closure_calculus": "não há módulo ou arquivo ClosureCalculus no repositório M-Core (busca por nome e por texto)",
    }
    # destinos dos dez limites lim D(x) = 0 com x nas formas 0/∞, ∞/0, …, extensão D(x) = D_{⌊x⌋}
    D0, D1 = mpmath.mpf(1), d1
    formas = [
        ("0₁/∞₁", "t^(−2)", "0⁺", 0), ("∞₁/0₁", "t^2", "∞", None), ("∞₁/∞₂", "t^(−1)", "0⁺", 0),
        ("0₁/0₂", "t", "∞", None), ("0₁·∞₁", "1 (exato)", "1", 1), ("∞₁^(0₁)", "t^(1/t)", "1⁺", 1),
        ("0₁^(∞₁)", "t^(−t)", "0⁺", 0), ("√∞₁", "t^(1/2)", "∞", None), ("∞₁·∞₁", "t^2", "∞", None),
        ("∞₁!", "Γ(t+1)", "∞", None), ("0₁^(0₁)", "t^(−1/t)", "1⁻", 0)]
    destinos = []
    for nome, expr, dest, idxv in formas:
        if idxv is None:
            val, estado = "D_∞ (desconhecido; 0 ≤ D_∞ ≤ D_" + str(nmax) + " = " + f(D[nmax], 12) + ")", "ABERTA: equivale a D_N → 0, logo a RH pela ponte"
        elif idxv == 0:
            val, estado = "D_0 = 1 (exato, ATK.RiemannFaithful.DN_zero_eq_one)", "FALSA: o limite é 1, não 0"
        else:
            val, estado = "D_1 = 1 − (1−γ)²/(log 2π − γ) = " + f(D1, 30) + " (exato, ATK.GramExato.DN_um)", "FALSA: o limite é D_1 ≠ 0"
        destinos.append({"forma": nome, "x_em_t": expr, "destino_de_x": dest, "indice_limite": idxv if idxv is not None else "∞",
                         "lim_D": val, "equacao_lim_D_igual_0": estado})
    out["destinos_dos_limites"] = {
        "extensao": "D(x) = D_{⌊x⌋} (a extensão em degraus da sequência antítona; não exige derivada)",
        "parametrizacao": "0_a = t^(−a), ∞_a = t^a, t → +∞",
        "tabela": destinos,
        "generalizacao": "∞_a/∞_b = t^(a−b): a < b → 0⁺ (D_0 = 1); a = b → 1 (D_1); a > b → ∞ (D_∞)",
        "derivada": "na extensão em degraus D'(x) = 0 fora dos inteiros: a derivada não carrega informação; ela está nos saltos D_N − D_{N+1} = u_N²/s_N. x' → 0 também não determina o destino (x = √t: x → ∞ e x' → 0).",
        "conclusao": f"das {len(destinos)} formas, {sum(1 for x in destinos if x['indice_limite'] != '∞')} dão equações falsas (limite D_0 = 1 ou D_1 = 0,8582…) e {sum(1 for x in destinos if x['indice_limite'] == '∞')} levam ao destino ∞ e reproduzem a obrigação aberta D_∞ = 0; nenhuma substituição de zeros e infinitos determina D_∞."}
    # parâmetros de ordem da hierarquia D ≈ N^(−p) (log N)^(−q): p pela escala diádica, q pela do quadrado
    lam2 = [(n, mpmath.log(D[n] / D[2 * n]) / mpmath.log(2)) for n in (2, 5, 10, 25, 50, 100, 200, 375, nmax // 2) if 2 * n in D]
    qN = [(n, mpmath.log(D[n] / D[n * n]) / mpmath.log(2)) for n in range(5, int(mpmath.floor(mpmath.sqrt(nmax))) + 1)]
    lamn = [mpmath.log(D[n] / D[n + 1]) / mpmath.log(mpmath.mpf(n + 1) / n) for n in range(1, nmax)]
    meio = nmax // 2
    out["parametros_de_ordem"] = {
        "modelo": "D ≈ N^(−p) (log N)^(−q); Λ_n = log(D_n/D_{n+1}) / log((n+1)/n); telescopia exata log(D_1/D_N) = ∑ Λ_n log((n+1)/n)",
        "p": {"valor": "0 (liminf)", "kernel": "FINAL_ROOT.FronteiraDN.ordem_potencia_nula: não existe λ > 0 com D_{2N} ≤ 2^(−λ) D_N a partir de N₀ (sem hipótese)",
              "dados_ordem_diadica": [{"N": n, "log2_D_N_sobre_D_2N": f(v, 5)} for n, v in lam2],
              "media_Lambda_n": {"de": meio, "ate": nmax - 1, "valor": f(sum(lamn[meio - 1:]) / len(lamn[meio - 1:]), 5)}},
        "q": {"valor": "desconhecido: q > 0 eventual ⇒ D_N → 0 ⇒ RH (riemann_de_contracao_quadrado); q ≤ 1 sob o piso de Burnol (quadrado_exige_meio); sob RH, D_N ~ (2 + γ − ln 4π)/ln N dá q = 1",
              "dados_ordem_quadrado": [{"N": n, "log2_D_N_sobre_D_N2": f(v, 5)} for n, v in qN if n in (5, 10, 15, 20, 25, 30, 35, qN[-1][0])],
              "faixa_N_ge_10": [f(min(v for n, v in qN if n >= 10), 5), f(max(v for n, v in qN if n >= 10), 5)]},
        "fonte_externa": {"commit": "8616aa66de6394d3aa04ced066d43a06010ea61a", "arquivo": "atk-kernel/FINAL_ROOT/dependencies/classical-logarithmic-order.md",
                          "estado": "branch fora do main; 7 linhas de análise correta; aqui o parâmetro p do D_N concreto fica determinado pelo kernel"}}
    # escala do quadrado: D_{N²}/D_N nos dados e cadeias t, t², t⁴, …
    quad = [(n, D[n * n] / D[n]) for n in range(2, int(mpmath.floor(mpmath.sqrt(nmax))) + 1)]
    q10 = [r for n, r in quad if n >= 10]
    cadeias = []
    for t0 in (2, 3, 5, 6, 7):
        ns = [t0]
        while ns[-1] ** 2 <= nmax:
            ns.append(ns[-1] ** 2)
        cadeias.append({"t": t0, "N": ns, "D": [f(D[n], 10) for n in ns],
                        "alpha": [f(1 - D[ns[i + 1]] / D[ns[i]], 6) for i in range(len(ns) - 1)]})
    out["escala_quadrado"] = {
        "kernel": "ATK.ContracaoMultiescala (riemann_de_contracao_quadrado, quadrado_exige_meio)",
        "razao": "D_{N²}/D_N", "N_de": 2, "N_ate": quad[-1][0],
        "minimo": f(min(r for _, r in quad), 6), "maximo": f(max(r for _, r in quad), 6),
        "minimo_N_ge_10": f(min(q10), 6) if q10 else None, "maximo_N_ge_10": f(max(q10), 6) if q10 else None,
        "amostra": [{"N": n, "N2": n * n, "razao": f(r, 6)} for n, r in quad if n in (2, 3, 5, 10, 15, 20, 25, 30, 35, quad[-1][0])],
        "cadeias_t": cadeias,
        "leitura": "a janela aberta é 1/2 ≤ q < 1; com D_N ~ C₀/ln N a razão tende a 1/2. Dados finitos não decidem (amostra_finita_nao_decide)."}
    out["correcoes_ao_texto_externo"] = [
        f"D₁ = 0,3142575… é a normalização em (0,1) (denominador log 2π − γ − 1); o D_N do kernel tem D₁ = {f(d1, 12)} (ATK.GramExato.DN_um), e o CSV concorda até {mpmath.nstr(abs(D[1] - d1), 2)}.",
        f"A tabela D₂ = 0,173…, D₆₄ = 0,0112… não veio de execução registrada (o próprio texto o admite); os valores do repositório são D₂ = {f(D[2], 12)}, D₆₄ = {f(D[64], 12)}.",
        f"Na normalização do kernel, D_N → 0 ⟺ ∑_{{N≥2}} u_N²/s_N = D₁ = {f(D[1], 12)} (equivalentemente ∑_{{N≥1}} = 1); até N = {nmax} a soma vale {f(soma_u2s, 12)}.",
        f"A hipótese de from_minorant com a_n = 1/(n+2) falha em n = 0 e só vale em {len(harm_ok)} de {nmax} passos: a minorante harmônica por passo não serve para o D_N concreto.",
        "RH ⟺ ∑ β_k = +∞ (diádico) é correto, mas é reescrita da obrigação aberta: a forma por passo já está no kernel (ATK.BaezDuarteBridge.riemann_of_unbounded_relative_loss) e a recíproca exige NecessidadeRH.",
    ]
    out["revisao_branch_research_delta_frontier"] = {
        "branch": "research/delta-frontier-20261223", "commit": "65831277aa00ac8d0c1bc17b521666fa7a44e490",
        "ReciprocalFrontier.lean": "4 declarações; aritmética correta; terminal_bridge = riemann_of_iInf_zero; não compilado",
        "IndependentLossProducer.lean": "from_minorant: transferência condicional correta; model_increment: identidade do modelo 1/(n+1), não do D_N; a hipótese com a_n = 1/(n+2) é falsa para o D_N (n = 0)",
        "relacao_com_este_pacote": "incremento_inverso e telescopia_inversa daqui cobrem reciprocal_increment em forma de sequência; as demais são reexportações já compiladas"}
    return out


# ----------------------------------------------------------------------------------------------
# enriquecimento: commits, cadeias que fecham, detalhes por campo, leis, rotas, parâmetros


def gh_link(repo: str | None, commit: str | None, path: str | None, line=None) -> str | None:
    if not (commit and path) or not re.fullmatch(r"[0-9a-f]{7,40}", str(commit)):
        return None
    repo = repo or REPO_SLUG
    return f"https://github.com/{repo}/blob/{commit}/{path}" + (f"#L{line}" if line else "")


def src_ref(d: dict | None, repo_key="repo") -> dict | None:
    """Normaliza um ponteiro de fonte de um registro FINAL_ROOT/*.json."""
    if not isinstance(d, dict):
        return None
    repo = d.get(repo_key) or d.get("repo_origem") or REPO_SLUG
    commit = d.get("commit") or d.get("commit_sha")
    path = d.get("path") or d.get("arquivo") or d.get("arquivo_origem")
    line = d.get("line") or d.get("linha")
    return {"repo": repo, "commit": commit, "blob": d.get("blob") or d.get("blob_sha") or d.get("hash"),
            "path": path, "linha": line, "declaracao": d.get("declaration") or d.get("declaracao"),
            "link": gh_link(repo, commit, path, line)}


def law_atlas() -> dict[str, dict]:
    p = rp("Audit/UNIVERSAL_LAW_ATLAS.json")
    if not p.exists():
        return {}
    a = json.loads(p.read_text(encoding="utf-8"))
    out = {}
    for key in ("conceptual_laws", "transport_laws"):
        for x in a.get(key) or []:
            if isinstance(x, dict) and x.get("id"):
                out[x["id"]] = dict(x, _colecao=key)
    return out


def parse_registro_unico_map() -> dict[str, str]:
    p = rp("atk-kernel/mcnf/registro_unico.py")
    if not p.exists():
        return {}
    m = re.search(r"LACUNAS = \[(.*?)\]", p.read_text(encoding="utf-8"), flags=re.S)
    return dict(re.findall(r'\("(\w+)",\s*"(\w+)"\)', m.group(1))) if m else {}


def enrich(campos, recs, obr, idx, cited, closure) -> dict:
    closure_files = set(closure["local"].values())
    atlas = law_atlas()
    field_of_obl = {c["registro_OBL"]["id"]: c["campo"] for c in campos if c["registro_OBL"]}

    # detalhe por campo: registro OBL, SIG, CERT, WIT, registro do Railway
    detalhe = {}
    for c in campos:
        obl = recs.get(c["registro_OBL"]["id"]) if c["registro_OBL"] else None
        od = (obl or {}).get("data", {})
        sig = (recs.get(c["registro_SIG"]) or {}).get("data", {}) if c["registro_SIG"] else {}
        cert = (recs.get(c["registro_CERT"]) or {}).get("data", {}) if c["registro_CERT"] else {}
        cc = od.get("cadeia_certificada") or {}
        reg = obr.get(c["obrigacao_registro"]) or {}
        falta = reg.get("falta_parametrizada") or {}
        detalhe[c["campo"]] = {
            "OBL": c["registro_OBL"]["id"] if c["registro_OBL"] else None,
            "nome": (od.get("obrigacao") or {}).get("nome"),
            "enunciado_exato": (od.get("obrigacao") or {}).get("enunciado_exato"),
            "fonte_original": src_ref((od.get("obrigacao") or {}).get("fonte_original")),
            "status_OBL": (od.get("meta") or {}).get("status"),
            "premissas": [{"id": p.get("id"), "status": p.get("status"), "enunciado": p.get("enunciado"),
                           "fonte": src_ref(p.get("fonte")), "escopo": p.get("scope")} for p in od.get("premissas") or []],
            "cadeia_certificada": ({"declaracao": cc.get("declaracao"), "arquivo": cc.get("arquivo_origem"), "linha": cc.get("linha"),
                                    "commit": cc.get("commit"), "print_axioms": cc.get("print_axioms"), "status": cc.get("status"),
                                    "link": gh_link(REPO_SLUG, cc.get("commit"), cc.get("arquivo_origem"), cc.get("linha"))}
                                   if cc.get("commit") and cc.get("commit") != "TO_RECOVER" else None),
            "SIG": ({"id": c["registro_SIG"], "enunciado": sig.get("enunciado"),
                     "fonte": src_ref((sig.get("premissas") or {}).get("contexto_por_referencia"))} if sig else None),
            "CERT": ({"id": c["registro_CERT"], "status": (cert.get("premissas") or {}).get("status"),
                      "fonte": src_ref((cert.get("premissas") or {}).get("source"))} if cert else None),
            "WIT": [{"id": w, "enunciado": (recs[w]["data"].get("enunciado")),
                     "conclusao": (recs[w]["data"].get("conclusao") or {}), "fonte": src_ref((recs[w]["data"].get("premissas") or {}).get("referencia"))}
                    for w in c["registros_WIT"] if w in recs],
            "registro": {"id": c["obrigacao_registro"], "estado": reg.get("estado"), "referencia": reg.get("referencia"),
                         "parametros": falta.get("P_parametros"), "dependencias": falta.get("D_dependencias"),
                         "certificado_exigido": falta.get("V_certificado_exigido")},
        }

    # registro completo do Railway
    registro_completo = []
    for k, o in obr.items():
        evs = []
        for e in o.get("evidencia_kernel") or []:
            arq = "atk-kernel/" + e["arquivo"] if e.get("arquivo") else None
            d = idx.get(e.get("teorema"))
            evs.append({"teorema": e.get("teorema"), "designado": e.get("designado"), "resultado_kernel": e.get("resultado_kernel"),
                        "axiomas": e.get("axiomas"), "arquivo": arq, "linha": d["line"] if d else None,
                        "no_fecho_de_FINAL_ROOT": arq in closure_files if arq else False,
                        "sha256_auditado": e.get("sha256_auditado"), "fonte_inalterada": e.get("fonte_inalterada"),
                        "link": permalink(arq, d["line"] if d else None) if arq and rp(arq).exists() else None})
        falta = o.get("falta_parametrizada") or {}
        registro_completo.append({"id": k, "linha": o.get("linha"), "papel": o.get("papel"), "estado": o.get("estado"),
                                  "estado_declarado": o.get("estado_declarado_original"), "verificado_pelo_kernel": o.get("verificado_pelo_kernel"),
                                  "vetor": o.get("vetor"), "enunciado_lean": o.get("enunciado_lean"), "referencia": o.get("referencia"),
                                  "dependencias": falta.get("D_dependencias"), "evidencia_kernel": evs})

    # cadeias que fecham no kernel (incondicionais): registro VERIFIED + termos de campo + transportes
    fecham = [r for r in registro_completo if r["estado"] == "VERIFIED"]
    for c in campos:
        t = c["termo_kernel"]
        if t and c["obrigacao_registro"] == "sem_registro":
            fecham.append({"id": c["campo"], "linha": "BSD", "papel": "campo", "estado": "TERMO_NO_KERNEL_SEM_REGISTRO_VERIFIED",
                           "enunciado_lean": c["enunciado_lean"], "referencia": "Mordell 1922; Weil 1929" if c["campo"] == "mordellWeil" else None,
                           "evidencia_kernel": [{"teorema": t["termo"], "arquivo": t["arquivo"], "linha": t["linha"],
                                                 "no_fecho_de_FINAL_ROOT": t["arquivo"] in closure_files,
                                                 "link": permalink(t["arquivo"], t["linha"])}]})

    # rotas condicionais
    rotas = []
    for rid in sorted(r for r in recs if r.startswith("COND-")):
        d = recs[rid]["data"]
        rota = d.get("rota") or {}
        prem = d.get("premissas") or []
        rotas.append({"id": rid, "teorema": rota.get("teorema"), "conclusao": rota.get("conclusao_terminal"),
                      "fonte": src_ref(rota.get("fonte_demonstracao")), "status": rota.get("status_demonstracao") or (d.get("meta") or {}).get("status"),
                      "obrigacao": d.get("obrigacao") if isinstance(d.get("obrigacao"), str) else (d.get("obrigacao") or {}).get("id") if isinstance(d.get("obrigacao"), dict) else None,
                      "campos": sorted({field_of_obl[o] for o in recs[rid]["obl_refs"] if o in field_of_obl}),
                      "premissas": [{"id": p.get("id"), "enunciado": p.get("enunciado"), "status": p.get("status")} for p in prem]})

    # leis
    leis = []
    for rid in sorted(r for r in recs if r.startswith("LAW-")):
        d = recs[rid]["data"]
        lei = d.get("lei") or {}
        at = atlas.get(lei.get("id_atlas")) or {}
        sp = (d.get("source_pointers") or [{}])[0]
        obl = d.get("obrigacao") if isinstance(d.get("obrigacao"), str) else None
        leis.append({"id": rid, "id_atlas": lei.get("id_atlas"), "enunciado": at.get("statement") or at.get("name"),
                     "escopo": lei.get("scope") or at.get("scope"), "status": (d.get("meta") or {}).get("status"),
                     "obrigacao": obl, "campo": field_of_obl.get(obl),
                     "fonte": {"arquivo": sp.get("arquivo"), "linha": sp.get("linha"), "commit": sp.get("commit"),
                               "link": gh_link(sp.get("repo"), sp.get("commit"), sp.get("arquivo"), sp.get("linha"))}})

    # parâmetros divergentes entre as fontes (o que está em "fail" por parâmetro, não por matemática)
    conv = {campo: ob for ob, campo in parse_convergencia_map()}
    unico = parse_registro_unico_map()
    divergencias = []
    for c in campos:
        f = c["campo"]
        a, b = conv.get(f), unico.get(f)
        if a != b:
            divergencias.append({"campo": f, "tipo": "MAPEAMENTO_CAMPO_OBRIGACAO",
                                 "convergencia_py": a or "sem_registro", "registro_unico_py": b,
                                 "efeito": "FINAL_ROOT_real (convergencia.py) e registro único contam o campo por obrigações diferentes"})
        reg = obr.get(b or a or "") or {}
        if c["termo_kernel"] and reg and reg.get("estado") != "VERIFIED":
            divergencias.append({"campo": f, "tipo": "TERMO_NO_KERNEL_E_REGISTRO_NAO_VERIFICADO",
                                 "obrigacao": b or a, "estado_registro": reg.get("estado"),
                                 "estado_declarado": reg.get("estado_declarado_original"),
                                 "termo": c["termo_kernel"]["termo"], "arquivo": c["termo_kernel"]["arquivo"], "linha": c["termo_kernel"]["linha"],
                                 "correcao_exata_proposta": [
                                     f"atk-kernel/scripts/obligations.json: acrescentar {{\"id\": \"{b or a}\", \"status\": \"PROVADA_NO_KERNEL\", \"proof_theorem\": \"{c['termo_kernel']['termo']}\"}}",
                                     f"atk-kernel/mcnf/convergencia.py lacunas14: (None, \"{f}\") → (\"{b or a}\", \"{f}\")",
                                     f"atk-kernel/audits/auditoria_axiomas.tsv: linha TEOREMA OK {c['termo_kernel']['termo']} com o #print axioms observado",
                                     "efeito esperado: FINAL_ROOT_real passa de 1/14 a 2/14"],
                                 "aplicada": False,
                                 "motivo_nao_aplicada": "obligations.json, convergencia.py e a auditoria TSV alimentam o Railway; a mudança fica proposta para decisão humana"})
        st = (recs.get(c["registro_OBL"]["id"]) or {}).get("status") if c["registro_OBL"] else None
        if c["termo_kernel"] and st and "RECOVERED" in st:
            divergencias.append({"campo": f, "tipo": "OBL_HISTORICO_COM_TERMO_ATUAL", "OBL": c["registro_OBL"]["id"], "status_OBL": st,
                                 "termo_atual": c["termo_kernel"]["termo"],
                                 "efeito": "o registro OBL ainda descreve só um certificado histórico; o termo atual está no kernel"})

    # nomes citados em FINAL_ROOT.lean fora do fecho de imports (exigiriam import novo)
    fora_do_fecho = sorted(n for n in cited if n in idx and idx[n]["file"] not in closure_files)

    return {"detalhe": detalhe, "registro_completo": registro_completo, "fecham": fecham, "rotas": rotas, "leis": leis,
            "divergencias": divergencias, "fora_do_fecho": fora_do_fecho}


# ----------------------------------------------------------------------------------------------
# SMT: um único AST serve ao arquivo .smt2 e ao avaliador


def smt_model(M: dict):
    fields = M["order"]
    meta = ["meta_complete", "meta_faithful", "meta_provenance", "meta_empirical"]
    free = fields + meta + ["ALVO", "REAIS"]
    defs = [  # (nome, expressão, teorema Lean que a justifica)
        ("LACUNAS", ("and", *fields), "ATK.ConcreteProofGraph.exact_fields_iff"),
        ("FINAL_ROOT_REAL", ("and", *meta, "LACUNAS"), "ATK.FinalRootSpec.final_root_real_nonempty_iff"),
        ("RH_REAL", "rh", "ATK.ClosedMathReal.lacuna_rh_iff"),
        ("BEAL_REAL", "beal", "ATK.ClosedMathReal.lacuna_beal_iff"),
        ("PNP_REAL", "pnp", "ATK.ClosedMathReal.lacuna_pnp_iff"),
    ]
    axioms = [  # (expressão, justificativa)
        (("=>", "LACUNAS", "ALVO"), "ATK.ClosedMathReal.closedMath_real"),
        (("=>", "ALVO", "REAIS"), "ATK.ClosedMathReal.ClosedMathRealAlvo (definição: EnunciadosReais ∧ …)"),
        (("=>", "REAIS", ("and", "RH_REAL", "BEAL_REAL", "PNP_REAL")), "ATK.ClosedMathReal.EnunciadosReais (definição)"),
    ]
    for t in M["transports"]:
        axioms.append((("=>", ("and", *t["premissas"]), t["alvo"]) if len(t["premissas"]) > 1
                       else ("=>", t["premissas"][0], t["alvo"]), t["regra"]))
    facts = [(c["campo"], c["termo_kernel"]["teorema_pacote"]) for c in M["campos"] if c["termo_kernel"]]
    residual_and = ("and", *meta, *M["residuo"])
    queries = [
        ("nao_derivavel", ("not", "FINAL_ROOT_REAL"), "sat",
         "Os termos do kernel não forçam o FINAL_ROOT real: há modelo com FINAL_ROOT_REAL falso."),
        ("consistente", "FINAL_ROOT_REAL", "sat",
         "O esqueleto não refuta o FINAL_ROOT real: há modelo com FINAL_ROOT_REAL verdadeiro."),
        ("residuo_suficiente", ("and", residual_and, ("not", "FINAL_ROOT_REAL")), "unsat",
         "Metadados + 12 campos restantes forçam o FINAL_ROOT real (FINAL_ROOT.nonempty_iff_residuo)."),
        ("refutacao_esvazia", ("and", ("not", "REAIS"), "FINAL_ROOT_REAL"), "unsat",
         "Refutar os enunciados reais esvazia o tipo (FINAL_ROOT.vazio_se_refutado)."),
        ("rh_necessario", ("and", "FINAL_ROOT_REAL", ("not", "RH_REAL")), "unsat",
         "Habitar o FINAL_ROOT real exige RiemannHypothesis (lacuna_rh_iff)."),
    ]
    for f in M["residuo"]:
        queries.append((f"necessario_{f}", ("and", "FINAL_ROOT_REAL", ("not", f)), "unsat",
                        f"O campo {f} é necessário (nonempty_iff_campos)."))
    return free, defs, axioms, facts, queries


def smt_expr(e) -> str:
    if isinstance(e, str):
        return e
    op, *args = e
    if op == "and" and len(args) == 1:
        return smt_expr(args[0])
    return "(" + " ".join([op] + [smt_expr(a) for a in args]) + ")"


def smt_eval(e, env: dict) -> bool:
    if isinstance(e, str):
        return env[e]
    op, *a = e
    if op == "and":
        return all(smt_eval(x, env) for x in a)
    if op == "or":
        return any(smt_eval(x, env) for x in a)
    if op == "not":
        return not smt_eval(a[0], env)
    if op == "=>":
        return (not smt_eval(a[0], env)) or smt_eval(a[1], env)
    if op == "=":
        return smt_eval(a[0], env) == smt_eval(a[1], env)
    raise ValueError(op)


def smt_solve(M: dict) -> dict:
    """Avaliação exaustiva do esqueleto (substitui um solver SMT; o esqueleto é proposicional)."""
    free, defs, axioms, facts, queries = smt_model(M)
    fixed = {f: True for f, _ in facts}
    enum = [v for v in free if v not in fixed]
    models = []
    for bits in itertools.product((False, True), repeat=len(enum)):
        env = dict(fixed)
        env.update(zip(enum, bits))
        for name, expr, _ in defs:
            env[name] = smt_eval(expr, env)
        if all(smt_eval(a, env) for a, _ in axioms):
            models.append(env)
    res = {}
    for name, q, expected, _ in queries:
        sat = any(smt_eval(q, env) for env in models)
        res[name] = {"esperado": expected, "obtido": "sat" if sat else "unsat",
                     "confere": ("sat" if sat else "unsat") == expected}
    return {"atomos_livres": len(enum), "modelos_da_base": len(models), "consultas": res}


def gen_smt2(M: dict) -> str:
    free, defs, axioms, facts, queries = smt_model(M)
    L = [
        "; FINAL_ROOT.smt2 — gerado por FINAL_ROOT.py a partir de FINAL_ROOT.lean e da cadeia ATK.",
        "; Esqueleto proposicional da cadeia: cada átomo é uma proposição Lean; cada asserção cita o",
        "; teorema do kernel que a justifica. Não é uma prova: o kernel Lean é a autoridade.",
        "; Resultados esperados estão em cada (check-sat); FINAL_ROOT.py check os reavalia por",
        "; enumeração exaustiva (z3/cvc5 não estavam no ambiente de geração).",
        "(set-logic QF_UF)",
        "(set-option :produce-models true)",
        "",
        "; átomos livres: 14 campos de ATK.ClosedMathReal.Lacunas, 4 metadados da V2, alvo e enunciados reais",
    ]
    for v in free:
        L.append(f"(declare-const {v} Bool)")
    L += ["", "; definições (equivalências provadas no kernel)"]
    for name, expr, why in defs:
        L.append(f"; {why}")
        L.append(f"(define-fun {name} () Bool {smt_expr(expr)})")
    L += ["", "; implicações provadas no kernel"]
    for expr, why in axioms:
        L.append(f"; {why}")
        L.append(f"(assert {smt_expr(expr)})")
    L += ["", "; campos com termo no kernel"]
    for f, why in facts:
        L.append(f"; {why}")
        L.append(f"(assert {f})")
    L += ["", "; consultas"]
    for name, q, expected, desc in queries:
        L += [f"; [{name}] {desc}", f"; esperado: {expected}", "(push 1)", f"(assert {smt_expr(q)})",
              "(check-sat)", "(pop 1)"]
    L.append("(exit)")
    return "\n".join(L) + "\n"


# ----------------------------------------------------------------------------------------------
# DOT


def dot_id(s: str) -> str:
    return '"' + s.replace('"', '\\"') + '"'


def gen_dot(M: dict) -> str:
    L = ["// FINAL_ROOT.dot — gerado por FINAL_ROOT.py. Arestas = dependências demonstrativas no kernel.",
         "digraph FINAL_ROOT {", '  graph [rankdir=LR, fontname="DejaVu Sans", fontsize=10, newrank=true];',
         '  node [shape=box, style="rounded,filled", fontname="DejaVu Sans", fontsize=9, fillcolor="#ffffff"];',
         '  edge [fontname="DejaVu Sans", fontsize=8, color="#555555"];', ""]
    L.append('  FR [label="FINAL_ROOT.FinalRootReal H Y c f pr e\\n(sem habitante terminal)", fillcolor="#fde2e2", penwidth=2];')
    L.append('  META [label="metadados V2\\ncomplete · faithful · provenance · empirical", fillcolor="#f3f3f3"];')
    L.append('  LAC [label="ATK.ClosedMathReal.Lacunas H Y\\n(14 campos)", fillcolor="#fff4d6"];')
    L.append('  ALVO [label="ClosedMathRealAlvo H Y", fillcolor="#e3ecfb"];')
    L.append('  REAIS [label="EnunciadosReais\\nRH ∧ Beal ∧ NS(A) ∧ P≠NP ∧ BSD", fillcolor="#e3ecfb"];')
    L.append('  FR -> META [label="final_root_real_nonempty_iff", dir=both];')
    L.append('  FR -> LAC [label="final_root_real_nonempty_iff", dir=both];')
    L.append('  LAC -> ALVO [label="closedMath_real"];')
    L.append('  ALVO -> REAIS [label="definição"];')
    L.append('  REAIS -> FR [label="vazio_se_refutado (¬REAIS ⇒ vazio)", style=dashed, color="#b00020", fontcolor="#b00020"];')
    L.append("  subgraph cluster_campos {")
    L.append('    label="14 campos (ATK.ConcreteProofGraph.Endpoint)"; style="rounded"; color="#bbbbbb";')
    for c in M["campos"]:
        ok = c["estado"] == "TERMO_NO_KERNEL"
        reg = c["obrigacao_registro"]
        lbl = f"{c['campo']}\\n{c['enunciado_lean']}\\nregistro {reg} · {c['registro_OBL']['id'] if c['registro_OBL'] else '—'}"
        L.append(f'    {dot_id("F_" + c["campo"])} [label={dot_id(lbl)}, fillcolor="{"#d9f2d9" if ok else "#ffffff"}"];')
    L.append("  }")
    for c in M["campos"]:
        L.append(f'  {dot_id("F_" + c["campo"])} -> LAC [label="exact_fields_iff", arrowhead=onormal];')
    for c in M["campos"]:
        t = c["termo_kernel"]
        if t:
            L.append(f'  {dot_id("T_" + c["campo"])} [label={dot_id(t["termo"] + "\\n" + (t["arquivo"] or "") + ":" + str(t["linha"]))}, shape=note, fillcolor="#d9f2d9"];')
            L.append(f'  {dot_id("T_" + c["campo"])} -> {dot_id("F_" + c["campo"])} [label={dot_id(t["teorema_pacote"])}, color="#2e7d32"];')
    for t in M["transports"]:
        for p in t["premissas"]:
            L.append(f'  {dot_id("F_" + p)} -> {dot_id("F_" + t["alvo"])} [label={dot_id(t["regra"].split(".")[-1])}, style=dotted];')
    L.append('  PROD [label="ATK.FinalRoot.Produtores M\\n+ PontesRestantes M", fillcolor="#f3f3f3"];')
    L.append('  RAIZ [label="ATK.FinalRoot.Raiz M\\n(SevenStatements paramétrico)", fillcolor="#f3f3f3"];')
    L.append('  PROD -> RAIZ [label="raiz_de_produtores"];')
    L.append('  RAIZ -> PROD [label="produtores_fieis_de_raiz (RH, Beal)", style=dashed];')
    L.append("}")
    return "\n".join(L) + "\n"


# ----------------------------------------------------------------------------------------------
# TOML / YAML


def toml_str(s) -> str:
    return json.dumps(s, ensure_ascii=False)


def gen_toml(M: dict) -> str:
    manifest = json.loads(read(LAKE["manifest"]))
    revs = {p["name"]: p.get("rev") for p in manifest.get("packages", [])}
    toolchain = read(LAKE["toolchain"]).strip()
    fr = M["registro"]["FINAL_ROOT_real"]
    L = ["# FINAL_ROOT.toml — gerado por FINAL_ROOT.py. Parâmetros e configuração de execução.", "",
         "[pacote]",
         f"raiz_lean = {toml_str('FINAL_ROOT.FinalRootReal')}",
         f"modulo = {toml_str('FINAL_ROOT.FINAL_ROOT')}",
         f"arquivo = {toml_str(CHAIN['pacote'])}",
         f"lean_lib = {toml_str('FINAL_ROOT')}",
         f"comando_build = {toml_str('lake build FINAL_ROOT')}",
         f"diretorio_lake = {toml_str('atk-kernel')}", "",
         "[toolchain]",
         f"lean = {toml_str(toolchain)}",
         f"mathlib = {toml_str(revs.get('mathlib'))}",
         f"grh = {toml_str(revs.get('GRH'))}",
         f"lakefile = {toml_str(LAKE['lakefile'])}",
         f"manifest = {toml_str(LAKE['manifest'])}", "",
         "[especificacao]",
         f"tipo = {toml_str('ATK.FinalRootSpec.FINAL_ROOT (ATK.FinalRootSpec.SReal H Y c f pr e)')}",
         f"criterio_exato = {toml_str('ATK.FinalRootSpec.final_root_real_nonempty_iff')}",
         f"campos = {toml_str(M['order'])}",
         f"parametros_modelo = {toml_str(['H : ATK.Conditional.Hodge.HodgeModel.{0, 0}', 'Y : ATK.Conditional.YangMills.YMModel.{0, 0, 0}'])}",
         f"metadados = {toml_str(['complete', 'faithful', 'provenance', 'empiricalValidation'])}", "",
         "[politica]",
         f"axiomas_permitidos = {toml_str(ALLOWED_AXIOMS)}",
         f"tokens_proibidos = {toml_str(FORBIDDEN_TOKENS)}",
         "sem_circularidade = true", "sem_testemunha_artificial = true", "evidencia_de_kernel_obrigatoria = true",
         "formato_auxiliar_bloqueia_prova = false", "formato_auxiliar_substitui_habitante = false", "",
         "[estado]",
         f"campos_com_termo_no_kernel = {len(M['com_termo'])}",
         "campos_total = 14",
         f"residuo = {toml_str(M['residuo'])}",
         f"registro_FINAL_ROOT_real = {toml_str(fr.get('fechadas'))}",
         "habitante_terminal = false", "terminal_certified = false",
         f"registro_atualizado = {toml_str(M['registro']['atualizado'])}", "",
         "[fontes]",
    ]
    for k, v in CHAIN.items():
        L.append(f"{k} = {toml_str(v)}")
    L += [f"registro = {toml_str(REGISTRO)}", f"convergencia = {toml_str(CONVERGENCIA)}",
          f"auditoria_axiomas = {toml_str(AXIOM_TSV)}", f"registros = {toml_str(RECORDS_DIR + '/')}"]
    return "\n".join(L) + "\n"


def yaml_scalar(s) -> str:
    return json.dumps(s, ensure_ascii=False)


def gen_yaml(M: dict) -> str:
    steps = [
        ("lake_build", "Compilar o alvo FINAL_ROOT no kernel Lean",
         "cd atk-kernel && lake exe cache get && lake build FINAL_ROOT 2>&1 | tee FINAL_ROOT/FINAL_ROOT.build.log",
         ["atk-kernel/FINAL_ROOT/FINAL_ROOT.lean", "atk-kernel/lakefile.toml", "atk-kernel/lake-manifest.json", "atk-kernel/lean-toolchain"],
         ["atk-kernel/.lake/build/lib/lean/FINAL_ROOT/FINAL_ROOT.olean", "atk-kernel/.lake/build/lib/lean/FINAL_ROOT/FINAL_ROOT.ilean",
          "atk-kernel/FINAL_ROOT/FINAL_ROOT.build.log"], "NAO_EXECUTADO"),
        ("lake_build_dn", "Compilar o alvo FINAL_ROOT_DN (fronteira de D_N)",
         "cd atk-kernel && lake build FINAL_ROOT_DN 2>&1 | tee -a FINAL_ROOT/FINAL_ROOT.build.log",
         [FRONTEIRA_DN], ["atk-kernel/.lake/build/lib/lean/FINAL_ROOT/FronteiraDN.olean"], "NAO_EXECUTADO"),
        ("print_axioms", "Reverificar o arquivo e capturar #print axioms",
         "cd atk-kernel && lake env lean FINAL_ROOT/FINAL_ROOT.lean 2>&1 | tee -a FINAL_ROOT/FINAL_ROOT.build.log",
         ["atk-kernel/FINAL_ROOT/FINAL_ROOT.lean"], ["atk-kernel/FINAL_ROOT/FINAL_ROOT.build.log"], "NAO_EXECUTADO"),
        ("preservar_artefatos", "Copiar .olean/.ilean e o log para o armazenamento de artefatos (não versionar binários)",
         "cp atk-kernel/.lake/build/lib/lean/FINAL_ROOT/FINAL_ROOT.{olean,ilean} <artefatos>/",
         ["atk-kernel/.lake/build/lib/lean/FINAL_ROOT/"], ["<artefatos>/FINAL_ROOT.olean", "<artefatos>/FINAL_ROOT.ilean"], "NAO_EXECUTADO"),
        ("observar_axiomas", "Gravar a auditoria observada em FINAL_ROOT.axioms.json",
         "python3 atk-kernel/FINAL_ROOT/FINAL_ROOT.py observe atk-kernel/FINAL_ROOT/FINAL_ROOT.build.log",
         ["atk-kernel/FINAL_ROOT/FINAL_ROOT.build.log"], ["atk-kernel/FINAL_ROOT/FINAL_ROOT.axioms.json"], "AGUARDA_LOG"),
        ("gerar", "Regenerar os formatos derivados a partir das fontes canônicas",
         "python3 atk-kernel/FINAL_ROOT/FINAL_ROOT.py generate", list(CHAIN.values()) + [REGISTRO, RECORDS_DIR + "/"],
         [f"atk-kernel/FINAL_ROOT/{f}" for f in GENERATED_TEXT], "EXECUTADO"),
        ("smt", "Avaliar o esqueleto proposicional (z3 opcional)",
         "python3 atk-kernel/FINAL_ROOT/FINAL_ROOT.py check  # ou: z3 atk-kernel/FINAL_ROOT/FINAL_ROOT.smt2",
         ["atk-kernel/FINAL_ROOT/FINAL_ROOT.smt2"], [], "EXECUTADO_POR_ENUMERACAO"),
        ("pdf", "Compilar o texto científico",
         "python3 atk-kernel/FINAL_ROOT/FINAL_ROOT.py pdf", ["atk-kernel/FINAL_ROOT/FINAL_ROOT.tex", "atk-kernel/FINAL_ROOT/FINAL_ROOT.dot"],
         ["atk-kernel/FINAL_ROOT/FINAL_ROOT.pdf"], "EXECUTADO"),
        ("integridade", "Recalcular as somas SHA-256",
         "python3 atk-kernel/FINAL_ROOT/FINAL_ROOT.py sha256 && sha256sum -c atk-kernel/FINAL_ROOT/FINAL_ROOT.sha256",
         ["atk-kernel/FINAL_ROOT/"], ["atk-kernel/FINAL_ROOT/FINAL_ROOT.sha256"], "EXECUTADO"),
        ("certificar", "Emitir certificado terminal: só com habitante de FINAL_ROOT.FinalRootReal, build e auditoria transitiva",
         "(manual; exige termo Lean do tipo terminal — hoje inexistente)", [], ["atk-kernel/FINAL_ROOT/FINAL_ROOT.certificate.json"], "BLOQUEADO_SEM_HABITANTE"),
    ]
    L = ["# FINAL_ROOT.yaml — gerado por FINAL_ROOT.py. Orquestração dos processos do pacote.",
         "# Estados: EXECUTADO (nesta geração), NAO_EXECUTADO (exige Lean), BLOQUEADO_* (falta matemática).",
         "pacote:", f"  raiz: {yaml_scalar('FINAL_ROOT.FinalRootReal')}", f"  autoridade: {yaml_scalar(CHAIN['pacote'])}",
         f"  indice: {yaml_scalar('atk-kernel/FINAL_ROOT/FINAL_ROOT.json')}",
         f"  principio: {yaml_scalar('Uma única matemática em vários formatos; nenhum formato auxiliar bloqueia uma prova válida nem substitui um habitante terminal.')}",
         "estado:", f"  campos_com_termo_no_kernel: {len(M['com_termo'])}", "  campos_total: 14",
         f"  residuo: {yaml_scalar(M['residuo'])}", "  habitante_terminal: false", "  terminal_certified: false",
         f"  registro_FINAL_ROOT_real: {yaml_scalar(M['registro']['FINAL_ROOT_real'].get('fechadas'))}",
         "pipeline:"]
    for sid, desc, cmd, ins, outs, st in steps:
        L += [f"  - id: {sid}", f"    descricao: {yaml_scalar(desc)}", f"    comando: {yaml_scalar(cmd)}",
              f"    entradas: {yaml_scalar(ins)}", f"    saidas: {yaml_scalar(outs)}", f"    estado: {st}"]
    L += ["integracao:",
          "  railway: " + yaml_scalar("leitura só (registro/GLOBAL_STATE.json via sincronização); este pacote não altera serviços nem dispara ciclos"),
          "  github_actions: " + yaml_scalar("os workflows do repositório terminam em startup_failure desde 2026-11-25; nenhum build automático do alvo FINAL_ROOT"),
          "  registro: " + yaml_scalar("atk-kernel/mcnf/convergencia.py calcula FINAL_ROOT_real k/14 a partir dos mesmos 14 campos"),
          "camadas:"]
    for nome, artefatos in LAYERS(M):
        L += [f"  - camada: {yaml_scalar(nome)}", f"    artefatos: {yaml_scalar(artefatos)}"]
    return "\n".join(L) + "\n"


def LAYERS(M: dict) -> list[tuple[str, list[str]]]:
    fams = M["law_families"]
    return [
        ("Fundamentos universais (leis, subleis, axiomas, classes numéricas)",
         [f"{RECORDS_DIR}/LAW-*.json ({sum(len(v) for v in fams.values())} registros, {len(fams)} famílias; estado CONCEPTUAL_NOT_KERNEL_VERIFIED)",
          "axiomas Lean permitidos: " + ", ".join(ALLOWED_AXIOMS), "ℕ ℤ ℚ ℝ ℂ da Mathlib (lake-manifest.json)"]),
        ("Núcleo semântico", ["ATK.ClosedMathReal.EnunciadosReais", "ATK.ClosedMathReal.ClosedMathRealAlvo",
                              "ATK.ClosedMathReal.tres_lacunas_iff (RH, Beal, P vs NP: campo ⟺ enunciado real)"]),
        ("Núcleo rígido", ["ATK.ConsolidatedProof.rigidCore", "ATK.ConcreteProofGraph.not_empty_at_initial",
                           f"resíduo atual: {len(M['residuo'])} campos"]),
        ("Operadores e vetores", ["vetores V/F/C/N do registro (registro/GLOBAL_STATE.json)", "atk-kernel/mcnf/convergencia.py",
                                  "FINAL_ROOT.py (operadores de geração, verificação e enumeração)"]),
        ("Parâmetros e invariantes", ["FINAL_ROOT.toml", "modelos H (Hodge) e Y (Yang–Mills)", "metadados c f pr e"]),
        ("Prova e refutação", ["FINAL_ROOT.nonempty_iff_campos", "FINAL_ROOT.nonempty_iff_residuo", "FINAL_ROOT.alvo_de_residuo",
                               "FINAL_ROOT.vazio_se_refutado", "ATK.FinalRoot.ns_depende_do_modelo", "ATK.FinalRoot.pnp_depende_do_modelo",
                               "ATK.FinalRoot.rota_contracao_morta", "FINAL_ROOT.smt2"]),
        ("Habitantes terminais", [f"campos com termo: {', '.join(M['com_termo'])}", "FINAL_ROOT.FinalRootReal: nenhum habitante"]),
        ("FINAL_ROOT.lean", [CHAIN["pacote"]]),
        ("Lake build + kernel Lean", ["lake build FINAL_ROOT", "FINAL_ROOT.olean / .ilean / .build.log (após build)"]),
        ("Certificação e auditoria transitiva", ["FINAL_ROOT.axioms.json", "FINAL_ROOT.certificate.json", "FINAL_ROOT.sha256",
                                                 "FINAL_ROOT.provenance.json"]),
        ("JSON · LaTeX · PDF", ["FINAL_ROOT.json", "FINAL_ROOT.tex", "FINAL_ROOT.pdf", "FINAL_ROOT.md", "FINAL_ROOT.dot"]),
    ]


# ----------------------------------------------------------------------------------------------
# JSON (adendos)


def load_existing(name: str) -> dict:
    p = PKG / name
    if p.exists():
        try:
            return json.loads(p.read_text(encoding="utf-8"))
        except ValueError:
            pass
    return {}


GERADOR = {"script": "atk-kernel/FINAL_ROOT/FINAL_ROOT.py", "comando": "python3 atk-kernel/FINAL_ROOT/FINAL_ROOT.py generate",
           "regra": "chaves anteriores preservadas; chaves deste gerador reescritas a cada geração"}


def formatos_table() -> list[dict]:
    out = []
    for nome, grupo, fin, path, existia, papel in FORMATOS:
        row = {"arquivo": nome, "grupo": grupo, "finalidade": fin, "caminho": path,
               "existia_em_main": existia, "papel": papel}
        if papel == "REQUER_LAKE_BUILD":
            p = (KERNEL / path) if path.startswith(".lake") else (REPO / path)
            row["existe_agora"] = p.exists()
            row["como_produzir"] = "cd atk-kernel && lake build FINAL_ROOT (ver FINAL_ROOT.yaml)"
        out.append(row)
    return out


def gen_index_json(M: dict) -> dict:
    d = load_existing("FINAL_ROOT.json")
    por_campo = {c["campo"]: {
        "enunciado_lean": c["enunciado_lean"], "obrigacao_registro": c["obrigacao_registro"],
        "estado_registro": c["estado_registro"], "estado": c["estado"],
        "OBL": c["registro_OBL"]["id"] if c["registro_OBL"] else None, "SIG": c["registro_SIG"], "CERT": c["registro_CERT"],
        "WIT": c["registros_WIT"], "leis": c["leis"], "rotas_condicionais": c["rotas_condicionais"],
        "termo_kernel": c["termo_kernel"]["termo"] if c["termo_kernel"] else None,
        "lacunas_linha": c["campo_lacunas"]["linha"]} for c in M["campos"]}
    por_decl = {}
    for c in M["campos"]:
        if c["termo_kernel"]:
            por_decl.setdefault(c["termo_kernel"]["termo"], []).append({"campo": c["campo"], "papel": "termo_do_campo"})
            por_decl.setdefault(c["termo_kernel"]["teorema_pacote"], []).append({"campo": c["campo"], "papel": "reexportacao"})
    for cd in M["chain_decls"]:
        por_decl.setdefault(cd["nome"], []).append({"papel": "cadeia", "arquivo": cd.get("arquivo"), "linha": cd.get("linha")})
    por_registro = {}
    for c in M["campos"]:
        for rid in ([c["registro_OBL"]["id"]] if c["registro_OBL"] else []) + [x for x in (c["registro_SIG"], c["registro_CERT"]) if x] \
                + c["registros_WIT"] + c["leis"] + c["rotas_condicionais"] + c["outros_registros"]:
            por_registro.setdefault(rid, []).append(c["campo"])
    por_obrigacao_registro = {c["obrigacao_registro"]: c["campo"] for c in M["campos"]}
    por_arquivo = {}
    for cd in M["chain_decls"]:
        if cd.get("arquivo"):
            por_arquivo.setdefault(cd["arquivo"], []).append(cd["nome"])
    por_arquivo[CHAIN["pacote"]] = [x["name"] for x in M["pkg_decls"]]
    d["formatos"] = formatos_table()
    d["indice_bidirecional"] = {
        "por_campo": por_campo, "por_declaracao": dict(sorted(por_decl.items())),
        "por_registro": dict(sorted(por_registro.items())), "por_obrigacao_registro": por_obrigacao_registro,
        "por_arquivo": dict(sorted(por_arquivo.items())),
        "leis_por_familia": M["law_families"], "rotas_condicionais": M["conds"],
    }
    d["estado_calculado"] = {
        "raiz_lean": "FINAL_ROOT.FinalRootReal", "criterio_exato": "FINAL_ROOT.nonempty_iff_campos",
        "campos_com_termo_no_kernel": f"{len(M['com_termo'])}/14", "com_termo": M["com_termo"],
        "residuo": M["residuo"], "habitante_terminal": False, "terminal_certified": False,
        "registro_FINAL_ROOT_real": M["registro"]["FINAL_ROOT_real"].get("fechadas"),
        "divergencia_registro_kernel": ({"campos": M["divergencia_registro"],
                                         "nota": "têm termo no kernel mas não têm obrigação própria no registro (convergencia.py os marca sem_registro), por isso o registro conta 1/14"}
                                        if M["divergencia_registro"] else None),
        "registro_atualizado": M["registro"]["atualizado"],
    }
    d["cadeias_que_fecham"] = M["fecham"]
    d["frente_DN"] = M["dn"]
    d["parametros_divergentes"] = M["divergencias"]
    d["detalhe_por_campo"] = M["detalhe"]
    d["registro_completo"] = M["registro_completo"]
    d["arquitetura_230"] = {
        "nota": "a arquitetura proposta de 230 componentes (infraestrutura 22, publicação 12, arquitetura anterior 121, componentes adicionais 109) não é exigência matemática; nenhum arquivo vazio foi criado",
        "infraestrutura_22": "ver 'formatos' (as 22 entradas mapeadas para arquivos reais ou para o build)",
        "arquitetura_anterior": f"reaproveitada: {RECORDS_DIR}/ ({len(M['records'])} registros OBL/SIG/CERT/WIT/COND/LAW/DEF) e os módulos ATK do fecho ({len(M['closure']['local'])})",
        "pendente": "a lista nominal de 'publicação 12' e 'componentes adicionais 109' não está no repositório; mapear quando existir"}
    d["gerado_por"] = GERADOR
    return d


def gen_dependencies_json(M: dict) -> dict:
    d = load_existing("FINAL_ROOT.dependencies.json")
    cl = M["closure"]
    d["campos_14"] = [{"campo": c["campo"], "enunciado_lean": c["enunciado_lean"], "estado": c["estado"],
                       "obrigacao_registro": c["obrigacao_registro"]} for c in M["campos"]]
    d["arestas_cadeia"] = (
        [{"de": f"campo:{c['campo']}", "para": "ATK.ClosedMathReal.Lacunas", "teorema": "ATK.ConcreteProofGraph.exact_fields_iff", "tipo": "conjuncao_exata"} for c in M["campos"]]
        + [{"de": "ATK.ClosedMathReal.Lacunas", "para": "FINAL_ROOT.FinalRootReal", "teorema": "ATK.FinalRootSpec.final_root_real_nonempty_iff", "tipo": "equivalencia"},
           {"de": "ATK.ClosedMathReal.Lacunas", "para": "ATK.ClosedMathReal.ClosedMathRealAlvo", "teorema": "ATK.ClosedMathReal.closedMath_real", "tipo": "implicacao"},
           {"de": "¬ATK.ClosedMathReal.EnunciadosReais", "para": "IsEmpty FINAL_ROOT.FinalRootReal", "teorema": "FINAL_ROOT.vazio_se_refutado", "tipo": "refutacao"}]
        + [{"de": c["termo_kernel"]["termo"], "para": f"campo:{c['campo']}", "teorema": c["termo_kernel"]["teorema_pacote"], "tipo": "habitante_de_campo"} for c in M["campos"] if c["termo_kernel"]]
        + [{"de": "campo:" + "+".join(t["premissas"]), "para": f"campo:{t['alvo']}", "teorema": t["regra"], "tipo": "transporte"} for t in M["transports"]])
    d["fecho_de_imports"] = {"raiz": "FINAL_ROOT.FINAL_ROOT", "modulos_locais": len(cl["local"]),
                             "modulos": list(cl["local"].keys()), "externos": cl["external"], "arestas": len(cl["edges"])}
    d["rotas_condicionais_detalhe"] = M["rotas"]
    d["auditoria_estatica_fontes"] = {
        "escopo": "texto dos módulos locais do fecho, sem comentários; não substitui #print axioms",
        "tokens": FORBIDDEN_TOKENS, "ocorrencias": M["forbidden_closure"]}
    d["gerado_por"] = GERADOR
    return d


def gen_witnesses_json(M: dict) -> dict:
    d = load_existing("FINAL_ROOT.witnesses.json")
    d["campos"] = [{"campo": c["campo"], "tipo": c["enunciado_lean"], "estado": c["estado"],
                    "termo": c["termo_kernel"], "registros_WIT_historicos": c["registros_WIT"],
                    "cadeia_certificada_historica": M["detalhe"][c["campo"]]["cadeia_certificada"],
                    "WIT": M["detalhe"][c["campo"]]["WIT"],
                    "OBL": c["registro_OBL"]} for c in M["campos"]]
    d["teoremas_incondicionais_da_cadeia"] = M["fecham"]
    d["habitante_terminal"] = {
        "tipo": "FINAL_ROOT.FinalRootReal H Y c f pr e", "termo": None, "estado": "INEXISTENTE",
        "condicao_exata": "FINAL_ROOT.nonempty_iff_residuo: metadados ∧ os 12 campos restantes",
        "residuo": M["residuo"],
        "nota": "os registros WIT-TERM históricos não são termos deste kernel; ficam como referência (RECONCILIATION_PENDING)"}
    d["gerado_por"] = GERADOR
    return d


def observed_axioms() -> dict | None:
    log = PKG / "FINAL_ROOT.build.log"
    if not log.exists():
        return None
    return parse_build_log(log.read_text(encoding="utf-8", errors="replace"))


def parse_build_log(text: str) -> dict:
    deps = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        deps[m.group(1)] = [x.strip() for x in m.group(2).split(",") if x.strip()]
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
        deps[m.group(1)] = []
    errors = [l.strip() for l in text.splitlines() if re.search(r"\berror\b", l)][:50]
    fora = {k: [a for a in v if a not in ALLOWED_AXIOMS] for k, v in deps.items()}
    fora = {k: v for k, v in fora.items() if v}
    return {"declaracoes": deps, "fora_da_lista": fora, "erros": errors,
            "sorryAx": any("sorryAx" in v for v in deps.values()),
            "aprovado": bool(deps) and not fora and not errors}


def gen_axioms_json(M: dict) -> dict:
    d = load_existing("FINAL_ROOT.axioms.json")
    obs = observed_axioms()
    d["declaracoes_auditadas"] = M["print_axioms"]
    d["observado"] = obs if obs else {"estado": "NAO_OBSERVADO",
                                      "motivo": "sem FINAL_ROOT.build.log: o alvo FINAL_ROOT ainda não foi compilado (sem Lean no ambiente de geração; GitHub Actions em startup_failure)"}
    d["evidencia_previa_kernel"] = {
        "auditoria_axiomas_tsv": {"arquivo": AXIOM_TSV, "data_ultimo_commit": (last_commit(AXIOM_TSV) or {}).get("data"),
                                  "declaracoes_da_cadeia": {cd["nome"]: cd["axiomas_tsv"] for cd in M["chain_decls"] if cd.get("axiomas_tsv") is not None}},
        "auditoria_local_20261222": {"arquivo": LOCAL_AUDIT, "linha": 4,
                                     "trecho": (read(LOCAL_AUDIT).splitlines()[3] if rp(LOCAL_AUDIT).exists() else None)},
    }
    d["tokens_proibidos_no_fonte"] = {"arquivo": CHAIN["pacote"], "tokens": FORBIDDEN_TOKENS, "ocorrencias": M["forbidden_pkg"]}
    d["gerado_por"] = GERADOR
    return d


def gen_certificate_json(M: dict) -> dict:
    d = load_existing("FINAL_ROOT.certificate.json")
    obs = observed_axioms()
    d["requisitos_avaliados"] = [
        {"requisito": "exact theorem type", "estado": "SATISFEITO",
         "evidencia": "FINAL_ROOT.nonempty_iff_campos / ATK.FinalRootSpec.final_root_real_nonempty_iff"},
        {"requisito": "kernel build", "estado": "SATISFEITO" if obs and obs["aprovado"] else "PENDENTE",
         "evidencia": "FINAL_ROOT.build.log" if obs else "lake build FINAL_ROOT não executado; módulos importados compilados na auditoria local de 2026-12-22 (" + LOCAL_AUDIT + ")"},
        {"requisito": "transitive axiom audit", "estado": "SATISFEITO" if obs and obs["aprovado"] else "PENDENTE",
         "evidencia": "FINAL_ROOT.axioms.json → observado"},
        {"requisito": "semantic fidelity", "estado": "PARCIAL",
         "evidencia": "RH, Beal e P vs NP: campo ⟺ enunciado real (ATK.ClosedMathReal.tres_lacunas_iff); Hodge e YM só sobre os modelos H, Y"},
        {"requisito": "source commit", "estado": "SATISFEITO", "evidencia": "FINAL_ROOT.provenance.json"},
        {"requisito": "proof term", "estado": "AUSENTE",
         "evidencia": f"nenhum termo de FINAL_ROOT.FinalRootReal; resíduo de {len(M['residuo'])} campos"},
    ]
    d["decisao"] = {"state": "OPEN", "terminal_certified": False,
                    "motivo": "sem habitante do tipo terminal; nenhum formato auxiliar emite certificado"}
    d["gerado_por"] = GERADOR
    return d


def gen_provenance_json(M: dict) -> dict:
    d = load_existing("FINAL_ROOT.provenance.json")
    fontes = []
    for nome, path in list(CHAIN.items()) + list(LAKE.items()) + [("registro", REGISTRO), ("convergencia", CONVERGENCIA),
                                                                  ("auditoria_axiomas", AXIOM_TSV), ("fronteira_dn", FRONTEIRA_DN),
                                                                  ("dn_csv", DN_CSV)]:
        if not rp(path).exists():
            continue
        c = last_commit(path)
        fontes.append({"papel": nome, "caminho": path, "blob": blob_sha(path), "sha256": sha256_file(path),
                       "ultimo_commit": c, "link": f"{GITHUB}/blob/{c['commit']}/{path}" if c else None})
    d["fontes"] = fontes
    d["fecho_de_imports"] = [{"modulo": m, "caminho": p, "blob": blob_sha(p)} for m, p in M["closure"]["local"].items()]
    d["registros_FINAL_ROOT"] = {"diretorio": RECORDS_DIR, "quantidade": len(M["records"])}
    d["base_inventario"] = BASE_INVENTARIO
    d["gerado_por"] = GERADOR
    return d


# ----------------------------------------------------------------------------------------------
# TeX e Markdown

TEX_ESC = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "$": r"\$", "#": r"\#", "_": r"\_",
           "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}"}


def tx(s) -> str:
    return "".join(TEX_ESC.get(ch, ch) for ch in str(s))


def tt(s) -> str:
    """Identificador em monoespaçado, com quebra permitida depois de `.` e `_`."""
    body = tx(s).replace(".", r".\allowbreak{}").replace(r"\_", r"\_\allowbreak{}")
    body = re.sub(r"(?<=[a-z])(?=[A-Z])", r"\\allowbreak{}", body)
    return r"\texttt{" + body + "}"


def lean_macros(tex: str) -> str:
    """Troca `\\lean{…}` do modelo por `tt(…)`, para que nomes longos quebrem nas margens."""
    return re.sub(r"\\lean\{((?:[^{}]|\\[{}])*)\}",
                  lambda m: tt(m.group(1).replace(r"\_", "_")), tex)


def lean_block(text: str) -> str:
    return "\\begin{Verbatim}[fontsize=\\footnotesize,breaklines=true,breakanywhere=true]\n" + text.rstrip() + "\n\\end{Verbatim}\n"


def decl_source(name: str, M: dict, max_lines: int = 40) -> str:
    for cd in M["chain_decls"]:
        if cd["nome"] == name and cd.get("arquivo"):
            lines = read(cd["arquivo"]).split("\n")
            start = cd["linha"] - 1
            while start > 0 and (lines[start - 1].strip().startswith(("/--", "-/")) or
                                 (lines[start - 1].strip() and not lines[start - 1].strip().startswith(("theorem", "def", "abbrev", "end", "#", "namespace", "open", "import")) and
                                  any(lines[k].strip().startswith("/--") for k in range(max(0, start - 8), start)))):
                start -= 1
            out = []
            for k in range(start, min(len(lines), cd["linha"] - 1 + max_lines)):
                if k > cd["linha"] and (not lines[k].strip()):
                    break
                out.append(lines[k])
            return "\n".join(out)
    return ""


def href(url: str | None, text: str) -> str:
    if not url:
        return tx(text)
    u = url.replace("\\", "/").replace("%", r"\%").replace("#", r"\#")
    return r"\href{" + u + "}{" + tx(text) + "}"


def short(sha: str | None) -> str:
    return (sha or "—")[:10]


def txb(s) -> str:
    """Texto comum com quebra permitida depois de `.`, `_` e `/`."""
    return tx(s).replace(".", r".\allowbreak{}").replace(r"\_", r"\_\allowbreak{}").replace("/", r"/\allowbreak{}")


def src_tex(ref: dict | None) -> str:
    if not ref or not ref.get("path"):
        return "—"
    txt = f"{ref['repo'].split('/')[-1]}@{short(ref.get('commit'))}:{ref['path']}" + (f":{ref['linha']}" if ref.get("linha") else "")
    return href(ref.get("link"), txt).replace(tx(txt), txb(txt)) if ref.get("link") else txb(txt)


def tex_dn(M: dict) -> str:
    dn = M["dn"]
    nm = dn.get("numerica") or {}
    L = [r"\section{Fronteira de $D_N$ (campo \texttt{rh})}\label{sec:dn}",
         "Módulo " + tt(dn["modulo"]) + " (alvo " + tt(dn["alvo_lake"]) + f", {dn['fecho_modulos']} módulos no fecho). "
         r"O resíduo é o \lean{DN} do kernel, normalizado por \lean{ATK.GramExato}: "
         r"$\|\chi\|^2=1$, $G_{11}=\int_0^\infty\{1/t\}^2dt=\log 2\pi-\gamma$, "
         r"$D_1=1-(1-\gamma)^2/(\log 2\pi-\gamma)$. Nenhum resultado abaixo prova $D_N\to0$.",
         "", r"\subsection*{Provas incondicionais e pontes (kernel)}",
         r"{\scriptsize\setlength{\tabcolsep}{3pt}\begin{longtable}{>{\raggedright}p{3.6cm}>{\raggedright}p{3.8cm}>{\raggedright\arraybackslash}p{9.0cm}}",
         r"\toprule nome (FINAL\_ROOT.FronteiraDN) & alvo no kernel & enunciado \\ \midrule \endhead"]
    for d in dn["declaracoes"]:
        alvo = d["alvo"] or ("(novo)" if d["novo"] else "—")
        loc = href(d["link"], f"{(d['alvo_arquivo'] or '').split('/')[-1]}:{d['alvo_linha']}") if d.get("alvo_arquivo") else ""
        L.append(f"{tt(d['nome'].split('.')[-1])} & {tt(alvo)} {loc} & {tt((d['alvo_assinatura'] or '')[:330])} \\\\")
    L += [r"\bottomrule\end{longtable}}", ""]
    if nm and nm.get("tabela"):
        L += [r"\subsection*{Números do repositório (\texttt{numerics/dn\_N1500\_prec45.csv})}",
              tx(f"Gerados por {nm['gerador_original']}; recalculados aqui com {nm['precisao_de_trabalho_digitos']} dígitos. {nm['certificacao']}."),
              "",
              r"\begin{itemize}\setlength{\itemsep}{1pt}",
              r"\item $D_1$: forma fechada " + tx(nm["D1_forma_fechada"]) + ", CSV " + tx(nm["D1_csv"]) + ", diferença " + tx(nm["D1_diferenca"]) + ".",
              r"\item $G_{11}$ (pivô $s_1$): CSV " + tx(nm["G11_csv"]) + r" $=\log 2\pi-\gamma$ (diferença " + tx(nm["G11_diferenca"]) + ").",
              r"\item $u_1^2=s_1(1-D_1)=$ " + tx(nm["u1_quadrado"]) + r" $=(1-\gamma)^2$ (diferença " + tx(nm["u1_diferenca"]) + ").",
              r"\item Monotonia: " + str(nm["violacoes_de_monotonia"]) + f" violações em {nm['N_max']} passos; pivôs de Schur positivos: " + ("sim" if nm["pivos_positivos"] else "não") + " (mínimo " + tx(nm["pivo_schur_minimo"]) + ").",
              r"\item $\sum_{N=2}^{" + str(nm["N_max"]) + r"} u_N^2/s_N = D_1-D_{" + str(nm["N_max"]) + "} =$ " + tx(nm["soma_u2_sobre_s_de_2_a_Nmax"]) + r"; alvo da soma infinita ($D_N\to0$): $D_1=$ " + tx(nm["alvo_soma_infinita_D1"]) + ".",
              r"\item $D_{" + str(nm["N_max"]) + r"}\ln(N+2)=$ " + tx(nm["D_Nmax_ln_Nmax_mais_2"]) + r"; constante $2+\gamma-\ln 4\pi=$ " + tx(nm["constante_2_mais_gamma_menos_ln_4pi"]) + " (a prevista sob RH). Evidência, não prova.",
              r"\end{itemize}", "",
              r"{\scriptsize\begin{longtable}{rlllll}",
              r"\toprule $N$ & $D_N$ & $T_N=1/D_N$ & $\Phi_N=\ln(D_1/D_N)$ & $1-D_N$ & $D_N\ln(N+2)$ \\ \midrule"]
        for r in nm["tabela"]:
            L.append(f"{r['N']} & {tx(r['D_N'])} & {tx(r['T_N'])} & {tx(r['Phi_N'])} & {tx(r['captura'])} & {tx(r['D_N_ln_N_mais_2'])} \\\\")
        L += [r"\bottomrule\end{longtable}}", "",
              r"\textbf{Escala diádica} $E_k=D_{2^k}$, $\beta_k=1-E_{k+1}/E_k$:", "",
              r"{\scriptsize\begin{longtable}{rrllll}",
              r"\toprule $k$ & $2^k$ & $E_k$ & $\beta_k$ & $(k+2)\beta_k$ & $\sum_{j<k}\beta_j$ \\ \midrule"]
        for r in nm["diadica"]:
            L.append(f"{r['k']} & {r['N']} & {tx(r['E_k'])} & {tx(r.get('beta_k', '—'))} & {tx(r.get('k_mais_2_vezes_beta', '—'))} & {tx(r['soma_beta_ate_k'])} \\\\")
        mh, md = nm["minorante_harmonica_por_passo"], nm["minorante_diadica"]
        L += [r"\bottomrule\end{longtable}}", "",
              tx(f"Minorante harmônica por passo ({mh['hipotese']}): vale em {mh['vale_em']} de {mh['de']} passos; primeira falha em n = {mh['primeira_falha_n']}. "
                 f"Minorante diádica: (k+2)β_k entre {md['minimo']} e {md['maximo']} para k ≤ {md['k_ate']}; {md['leitura']}."), ""]
    po = dn.get("parametros_de_ordem")
    if po:
        L += [r"\subsection*{Parâmetros de ordem do resíduo concreto}", tx(f"Modelo {po['modelo']}."), "", r"\begin{itemize}\setlength{\itemsep}{1pt}",
              r"\item $p$ = " + tx(po["p"]["valor"]) + ": " + txb(po["p"]["kernel"]) + tx(". Dados log₂(D_N/D_2N): ") +
              tx(", ".join(f"N={r['N']}: {r['log2_D_N_sobre_D_2N']}" for r in po["p"]["dados_ordem_diadica"])) +
              tx(f"; média de Λ_n em [{po['p']['media_Lambda_n']['de']}, {po['p']['media_Lambda_n']['ate']}] = {po['p']['media_Lambda_n']['valor']}."),
              r"\item $q$: " + tx(po["q"]["valor"]) + tx(". Dados log₂(D_N/D_{N²}): ") +
              tx(", ".join(f"N={r['N']}: {r['log2_D_N_sobre_D_N2']}" for r in po["q"]["dados_ordem_quadrado"])) +
              tx(f" (faixa para N ≥ 10: {po['q']['faixa_N_ge_10'][0]} a {po['q']['faixa_N_ge_10'][1]})."),
              r"\item Fonte externa: " + tt(po["fonte_externa"]["arquivo"]) + " @ " + href(f"{GITHUB}/commit/{po['fonte_externa']['commit']}", short(po["fonte_externa"]["commit"])) + " — " + tx(po["fonte_externa"]["estado"]) + ".",
              r"\end{itemize}", ""]
    dl = dn.get("destinos_dos_limites")
    if dl:
        L += [r"\subsection*{Destinos dos limites com zeros e infinitos parametrizados}",
              tx(f"Parametrização {dl['parametrizacao']}; extensão {dl['extensao']}."), "",
              r"{\scriptsize\setlength{\tabcolsep}{3pt}\begin{longtable}{>{\raggedright}p{1.5cm}>{\raggedright}p{1.6cm}>{\raggedright}p{1.0cm}>{\raggedright}p{7.6cm}>{\raggedright\arraybackslash}p{4.4cm}}",
              r"\toprule forma & $x(t)$ & destino & $\lim D(x)$ & equação $\lim D = 0$ \\ \midrule"]
        for r in dl["tabela"]:
            L.append(f"{tx(r['forma'])} & {tx(r['x_em_t'])} & {tx(r['destino_de_x'])} & {txb(r['lim_D'])} & {txb(r['equacao_lim_D_igual_0'])} \\\\")
        L += [r"\bottomrule\end{longtable}}", tx(dl["generalizacao"] + ". " + dl["derivada"] + " " + dl["conclusao"]), ""]
    eq = dn.get("escala_quadrado")
    if eq:
        L += [r"\textbf{Escala do quadrado} (" + tt(eq["kernel"]) + r"): razão $D_{N^2}/D_N$ para $N = " + f"{eq['N_de']}..{eq['N_ate']}" + "$ entre " + tx(eq["minimo"]) + " e " + tx(eq["maximo"]) +
              (" (para N ≥ 10: " + tx(eq["minimo_N_ge_10"]) + " a " + tx(eq["maximo_N_ge_10"]) + "). " if eq.get("minimo_N_ge_10") else ". ") + tx(eq["leitura"]), "",
              r"{\scriptsize\begin{longtable}{rll}", r"\toprule $t$ & cadeia $N = t, t^2, t^4, \ldots$ & $\alpha_k = 1 - D_{N_{k+1}}/D_{N_k}$ \\ \midrule"]
        for c in eq["cadeias_t"]:
            L.append(f"{c['t']} & {tx(', '.join(map(str, c['N'])))} & {tx(', '.join(c['alpha']) or '—')} \\\\")
        L += [r"\bottomrule\end{longtable}}", ""]
    tp = dn.get("teste_de_propostas_externas")
    if tp:
        L += [r"\subsection*{Teste das propostas: expansão em potências e sistema bilateral}",
              tx("Proposta: " + tp["ansatz"] + "."), "", r"\begin{itemize}\setlength{\itemsep}{1pt}"]
        L += [r"\item " + txb(x) for x in tp["kernel"]]
        L += [r"\item \textbf{Conclusão formal}: " + tx(tp["conclusao_formal"]), r"\end{itemize}",
              r"{\scriptsize\begin{longtable}{rlllll}",
              r"\toprule $N$ & $D_N$ & $N D_N$ & $D_N\ln N$ & $N(D_N-D_{N+1})$ & $D_N+N(D_N-D_{N+1})$ \\ \midrule"]
        for r in tp["amostras"]:
            L.append(f"{r['N']} & {tx(r['D_N'])} & {tx(r['N_vezes_D_N'])} & {tx(r['D_N_ln_N'])} & {tx(r['N_vezes_D_N_menos_D_N_mais_1'])} & {tx(r['R_N_discreto'])} \\\\")
        a, b, e = tp["ajuste_potencias_200_a_Nmax"], tp["ajuste_log_200_a_Nmax"], tp["extrapolacao_de_200_800_para_Nmax"]
        L += [r"\bottomrule\end{longtable}}",
              tx(f"Ajuste c₀ + c₁/N + c₂/N² em [200, {nm['N_max']}]: c₀ = {a['c0']}, c₁ = {a['c1']}, c₂ = {a['c2']}, erro máximo {a['erro_max']}. "
                 f"Ajuste a/ln N + b/ln² N: a = {b['a']}, b = {b['b']}, erro máximo {b['erro_max']}. "
                 f"Extrapolação de [200, 800] para N = {nm['N_max']}: real {e['real']}, potências {e['potencias']}, log {e['log']}. "
                 + tp["leitura_numerica"]), "", r"\begin{itemize}\setlength{\itemsep}{1pt}"]
        L += [r"\item " + tx(x) for x in tp["sistema_bilateral"]]
        L += [r"\item " + tx(tp[k]) for k in ("algebra_de_zeros_e_infinitos", "lhopital_de_potencias", "residuo_reindexado", "rota_multiescala", "closure_calculus")]
        L += [r"\end{itemize}", ""]
    if dn.get("correcoes_ao_texto_externo"):
        L += [r"\subsection*{Correções ao texto externo colado na conversa}", r"\begin{itemize}\setlength{\itemsep}{1pt}"]
        L += [r"\item " + txb(x) for x in dn["correcoes_ao_texto_externo"]]
        L += [r"\end{itemize}"]
    rb = dn.get("revisao_branch_research_delta_frontier")
    if rb:
        L += [r"\textbf{Revisão da branch} " + tt(rb["branch"]) + " (" + href(f"{GITHUB}/commit/{rb['commit']}", short(rb["commit"])) + "): " +
              "ReciprocalFrontier.lean — " + tx(rb["ReciprocalFrontier.lean"]) + "; IndependentLossProducer.lean — " + tx(rb["IndependentLossProducer.lean"]) + ". " + tx(rb["relacao_com_este_pacote"]) + "."]
    return "\n".join(L) + "\n"


def gen_tex(M: dict) -> str:
    fr = M["registro"]["FINAL_ROOT_real"]
    pkg_src = read(CHAIN["pacote"])
    smt = smt_solve(M)
    base = BASE_INVENTARIO

    rows = []
    for c in M["campos"]:
        rows.append(" & ".join([tt(c["campo"]), tt(c["enunciado_lean"]), tt(c["obrigacao_registro"]),
                                tx(c["registro_OBL"]["id"] if c["registro_OBL"] else "—"),
                                tt(c["estado_registro"] or "—"),
                                (tt(c["termo_kernel"]["termo"]) if c["termo_kernel"] else "aberto")]) + r" \\")

    fecham_rows = []
    for f in M["fecham"]:
        evs = "; ".join(
            (href(e.get("link"), "") and "") + tt(e["teorema"]) +
            (f" ({href(e.get('link'), (e.get('arquivo') or '') + (':' + str(e['linha']) if e.get('linha') else ''))})" if e.get("arquivo") else "") +
            (" — " + tx(", ".join(e["axiomas"])) if e.get("axiomas") else "")
            for e in f["evidencia_kernel"])
        fecham_rows.append(f"{tt(f['id'])} & {tx(f.get('linha') or '')} & {tt(f['enunciado_lean'])} & {txb(f.get('referencia') or '—')} & {evs} \\\\")

    reg_rows = []
    for r in M["registro_completo"]:
        v = r.get("vetor") or {}
        vec = f"{v.get('verdadeiro', 0)}/{v.get('falso', 0)}/{v.get('coexistente', 0)}/{v.get('nada', 0)}"
        reg_rows.append(f"{tt(r['id'])} & {tx(r.get('linha') or '')} & {tx(r.get('papel') or '')} & {tt(r['estado'] or '—')} & {vec} & {tt(r.get('enunciado_lean') or '')} & {tx(', '.join(r.get('dependencias') or []) or '—')} \\\\")

    det = []
    for c in M["campos"]:
        d = M["detalhe"][c["campo"]]
        t = c["termo_kernel"]
        L = [r"\subsection*{" + tx(f"{c['ordem']}. {c['campo']}") + " — " + tt(c["enunciado_lean"]) + "}",
             r"\begin{itemize}\setlength{\itemsep}{1pt}"]
        L.append(r"\item Campo de \lean{Lacunas}: " + tt(c["campo_lacunas"]["tipo"] or "") +
                 f" (\\texttt{{ClosedMathReal.lean}}:{c['campo_lacunas']['linha']}); doc: " + tx(c["campo_lacunas"]["doc"] or "—") + ".")
        L.append(r"\item Registro do Railway: " + tt(c["obrigacao_registro"]) + ", estado " + tt(c["estado_registro"] or "—") +
                 "; referência: " + txb(d["registro"]["referencia"] or "—") + ".")
        if d["registro"]["dependencias"]:
            L.append(r"\item Dependências no registro: " + tx(", ".join(d["registro"]["dependencias"])) + "; parâmetros: " +
                     txb(", ".join(d["registro"]["parametros"] or []) or "—") + ".")
        if d["registro"]["certificado_exigido"]:
            L.append(r"\item Certificado exigido: " + txb(d["registro"]["certificado_exigido"]) + ".")
        if d["OBL"]:
            L.append(r"\item Registro " + tx(d["OBL"]) + f" ({tx(d['nome'] or '')}, status " + tt(d["status_OBL"] or "—") +
                     "); fonte original: " + src_tex(d["fonte_original"]) + ".")
        for p in d["premissas"]:
            L.append(r"\item Premissa " + tx(p["id"]) + ": " + tt(p["status"] or "—") + (" — " + tt(p["enunciado"]) if p.get("enunciado") else "") +
                     "; fonte: " + src_tex(p["fonte"]) + ".")
        if d["cadeia_certificada"]:
            cc = d["cadeia_certificada"]
            L.append(r"\item Cadeia certificada (histórica): " + tt(cc["declaracao"] or "") + " em " +
                     href(cc["link"], f"{cc['arquivo']}:{cc['linha']} @ {short(cc['commit'])}") +
                     "; \\#print axioms: " + tx(", ".join(cc["print_axioms"] or [])) + "; status " + tt(cc["status"] or "") + ".")
        if d["SIG"]:
            L.append(r"\item " + tx(d["SIG"]["id"]) + ": " + tt(d["SIG"]["enunciado"] or "") + "; fonte: " + src_tex(d["SIG"]["fonte"]) + ".")
        if d["CERT"]:
            L.append(r"\item " + tx(d["CERT"]["id"]) + ": " + tt(d["CERT"]["status"] or "—") + "; fonte: " + src_tex(d["CERT"]["fonte"]) + ".")
        for w in d["WIT"]:
            L.append(r"\item " + tx(w["id"]) + " (histórico): " + tt((w["enunciado"] or "")[:200]) + "; fidelidade " +
                     tt((w["conclusao"] or {}).get("fidelidade") or "—") + ".")
        if t:
            L.append(r"\item \textbf{Termo no kernel}: " + tt(t["termo"]) + " (" + href(permalink(t["arquivo"], t["linha"]), f"{t['arquivo']}:{t['linha']}") +
                     "), reexportado como " + tt(t["teorema_pacote"]) + ".")
        else:
            L.append(r"\item \textbf{Termo no kernel}: nenhum. O campo é parte do resíduo.")
        if c["leis"] or c["rotas_condicionais"]:
            L.append(r"\item Leis ligadas: " + str(len(c["leis"])) + "; rotas condicionais ligadas: " +
                     (tx(", ".join(c["rotas_condicionais"])) or "—") + ".")
        L.append(r"\end{itemize}")
        det.append("\n".join(L))

    rotas_rows = []
    for r in M["rotas"]:
        np_ = len(r["premissas"])
        abertas = sum(1 for p in r["premissas"] if "OPEN" in str(p.get("status")))
        rotas_rows.append(f"{tx(r['id'])} & {tt(r['teorema'] or '')} & {tt(r['conclusao'] or '')} & {tx(', '.join(r['campos']) or '—')} & {src_tex(r['fonte'])} & {np_} ({abertas} abertas) \\\\")

    leis_rows = []
    for l in M["leis"]:
        f = l["fonte"]
        leis_rows.append(f"{tx(l['id'])} & {txb(l['enunciado'] or '—')} & {tx(l['campo'] or '—')} & {tt(l['escopo'] or '—')} & {href(f.get('link'), (f.get('arquivo') or '').split('/')[-1] + ':' + str(f.get('linha') or ''))} \\\\")

    div_items = []
    for dv in M["divergencias"]:
        if dv["tipo"] == "MAPEAMENTO_CAMPO_OBRIGACAO":
            div_items.append(r"\item " + tt(dv["campo"]) + ": \\texttt{convergencia.py} usa " + tt(dv["convergencia_py"]) +
                             ", \\texttt{registro\\_unico.py} usa " + tt(dv["registro_unico_py"] or "—") + ".")
        elif dv["tipo"] == "TERMO_NO_KERNEL_E_REGISTRO_NAO_VERIFICADO":
            div_items.append(r"\item " + tt(dv["campo"]) + ": termo " + tt(dv["termo"]) + " no kernel, mas a obrigação " + tt(dv["obrigacao"]) +
                             " está " + tt(dv["estado_registro"]) + ". Correção exata proposta (não aplicada): " +
                             "; ".join(txb(x) for x in dv["correcao_exata_proposta"]) + ".")
        else:
            div_items.append(r"\item " + tt(dv["campo"]) + ": " + tx(dv["OBL"]) + " ainda com status " + tt(dv["status_OBL"]) +
                             "; termo atual " + tt(dv["termo_atual"]) + ".")

    hab = []
    for c in M["campos"]:
        t = c["termo_kernel"]
        if t:
            hab.append(r"\textbf{" + tt(c["campo"]) + "} — " + tt(t["teorema_pacote"]) + " := " + tt(t["termo"]) + " (" +
                       href(permalink(t["arquivo"], t["linha"]), f"{t['arquivo']}:{t['linha']}") + "):\n" + lean_block(t["assinatura"] or ""))
    def lac_block():
        src = read(CHAIN["closed_math_real"]).split("\n")
        s = next(i for i, l in enumerate(src) if l.startswith("structure Lacunas"))
        e = next(i for i in range(s, len(src)) if not src[i].strip())
        return lean_block("\n".join(src[s:e]))
    prov_rows = []
    for nome, path in list(CHAIN.items()) + list(LAKE.items()):
        if rp(path).exists():
            c = last_commit(path)
            prov_rows.append(f"{txb(path)} & {tx(short(blob_sha(path)))} & " +
                             (href(f"{GITHUB}/commit/{c['commit']}", short(c['commit'])) + f" & {tx(c['data'][:10])}" if c else "(neste PR) & —") + r" \\")
    camadas = "\n".join(r"\item \textbf{" + tx(n) + "}: " + "; ".join(txb(x) for x in a) for n, a in LAYERS(M))
    formatos = "\n".join(" & ".join([tt(f[0]), tx(f[2]), tt(f[5]), "sim" if f[4] else "não"]) + r" \\" for f in FORMATOS)
    smt_rows = "\n".join(f"{tt(k)} & {v['esperado']} & {v['obtido']} \\\\" for k, v in smt["consultas"].items())
    manifest = json.loads(read(LAKE["manifest"]))
    revs = {p["name"]: p.get("rev") for p in manifest.get("packages", [])}

    tex = r"""% FINAL_ROOT.tex — gerado por FINAL_ROOT.py a partir de FINAL_ROOT.lean, da cadeia ATK, do registro e dos registros FINAL_ROOT/.
% Compilar: python3 FINAL_ROOT.py pdf   (xelatex; o grafo vem de FINAL_ROOT.dot)
\documentclass[10pt,a4paper]{article}
\usepackage{fontspec}
\setmainfont{DejaVu Serif}
\setsansfont{DejaVu Sans}
\setmonofont{DejaVu Sans Mono}[Scale=0.86]
% glifos ausentes na fonte monoespaçada (⟺, 𝓝): troca de fonte por classe de caractere
\newfontfamily\fallbackfont{FreeSerif}
\XeTeXinterchartokenstate=1
\newXeTeXintercharclass\FBclass
\XeTeXcharclass"27FA=\FBclass
\XeTeXcharclass"1D4DD=\FBclass
\XeTeXcharclass"2A05=\FBclass
\XeTeXcharclass"2A06=\FBclass
\XeTeXcharclass"22EF=\FBclass
\XeTeXinterchartoks 0 \FBclass = {\begingroup\fallbackfont}
\XeTeXinterchartoks 4095 \FBclass = {\begingroup\fallbackfont}
\XeTeXinterchartoks \FBclass 0 = {\endgroup}
\XeTeXinterchartoks \FBclass 4095 = {\endgroup}
\XeTeXinterchartoks \FBclass 4096 = {\endgroup}
\usepackage[english,portuguese]{babel}
\usepackage[a4paper,margin=2cm]{geometry}
\usepackage{fvextra}
\usepackage{longtable,booktabs,array}
\usepackage{graphicx}
\usepackage{xcolor}
\usepackage[colorlinks=true,linkcolor=black,urlcolor=blue!50!black,citecolor=black]{hyperref}
\setlength{\parskip}{0.4em}
\setlength{\parindent}{0pt}
\sloppy
\newcommand{\lean}[1]{\texttt{#1}}
\title{FINAL\_ROOT no kernel Lean: definição terminal, redução exata a 14 campos, resultados incondicionais e resíduo aberto}
\author{Ecossistema Shanti Draconis\\\small repositório \href{https://github.com/ShantiDraconis/M-Core}{ShantiDraconis/M-Core}, pacote \texttt{atk-kernel/FINAL\_ROOT}}
\date{Registro sincronizado em @@DATA@@ · base do inventário \href{@@BASEURL@@}{@@BASE@@}}
\begin{document}
\maketitle

\begin{abstract}
Este relatório descreve, sem acrescentar matemática que o kernel não verificou, o objeto terminal \lean{FINAL\_ROOT} do \texttt{atk-kernel} (Lean @@LEAN@@, Mathlib \texttt{@@MATHLIB@@}). O tipo terminal é \lean{FINAL\_ROOT.FinalRootReal H Y c f pr e}: o \lean{FINAL\_ROOT} da especificação fiel cuja única obrigação são as 14 lacunas reais \lean{ATK.ClosedMathReal.Lacunas H Y}. O kernel prova: (i) o tipo é habitado exatamente quando os quatro metadados e os 14 campos valem; (ii) dois campos têm termo incondicional no kernel (@@COMTERMO@@), além de pontes e ligações verificadas (Báez-Duarte, Leray, Cook–Levin, Bohr–Landau, fidelidade NS e P vs NP); (iii) os 12 campos restantes bastam e são necessários; (iv) para RH, Beal e P vs NP, cada campo equivale ao enunciado real; (v) refutar os enunciados reais esvazia o tipo. Nenhum habitante do tipo terminal existe: os 12 campos restantes contêm problemas abertos. Este documento \textbf{não} afirma a solução de nenhum problema do milênio. Estado do registro: FINAL\_ROOT\_real @@FRREAL@@, CLOSED\_MATH @@CLOSED@@, OPEN\_MATH @@OPEN@@ (vetores V/F/C/N).
\end{abstract}

\begin{otherlanguage}{english}
\begin{abstract}
We document the terminal object \lean{FINAL\_ROOT} of the \texttt{atk-kernel} Lean 4 development. The kernel proves that the faithful \lean{FINAL\_ROOT} type is inhabited if and only if four metadata propositions and 14 explicit fields hold; two fields (the Navier–Stokes enstrophy blow-up criterion in the genuine model, and finite Mordell–Weil rank over ℚ) have unconditional kernel terms; the remaining 12 fields are both sufficient and necessary, and for the Riemann hypothesis, Beal's conjecture and $P\neq NP$ each field is provably equivalent to the official statement. No inhabitant of the terminal type exists. This is a formalization report, not a claimed solution of any open problem.
\end{abstract}
\end{otherlanguage}

\tableofcontents

\section{Contribuição e escopo}
\begin{itemize}
\item \textbf{Definição terminal fixa} (\lean{ATK.FinalRootSpec.SReal}), que impede o habitante trivial da especificação aberta (\lean{statement := fun \_ => True}).
\item \textbf{Exatidão}: \lean{FINAL\_ROOT.nonempty\_iff\_campos} e \lean{FINAL\_ROOT.nonempty\_iff\_residuo}.
\item \textbf{Resultados incondicionais} já no kernel e usados pela cadeia (seção~\ref{sec:incond}).
\item \textbf{Resíduo explícito}: os 12 campos sem termo, com registro, premissas, fontes e commits (seção~\ref{sec:det}).
\item \textbf{Divergências de parâmetro} entre as fontes do registro, com a correção exata proposta (seção~\ref{sec:div}).
\end{itemize}
O fonte formal é \texttt{atk-kernel/FINAL\_ROOT/FINAL\_ROOT.lean} (apêndice~\ref{app:lean}); todos os formatos do pacote são gerados por \texttt{FINAL\_ROOT.py}. O alvo \lean{lake build FINAL\_ROOT} ainda não foi executado; os módulos importados foram compilados na auditoria local de 2026-12-22 (\texttt{registro/LOCAL\_KERNEL\_AUDIT\_20261222.txt}: ATK e ATKExtra, axiomas só \lean{propext}, \lean{Classical.choice}, \lean{Quot.sound}, \lean{sorryAx} 0).

\section{Definição terminal}
@@SPEC@@
A especificação fiel tem uma obrigação, as lacunas reais:
@@SREAL@@
As 14 lacunas:
@@LACUNAS@@
O alvo real e os enunciados reais:
@@ALVO@@

\section{Teorema de exatidão}
\textbf{Teorema (\lean{ATK.FinalRootSpec.final\_root\_real\_nonempty\_iff}).}
@@EXATO@@
\textbf{Teorema (\lean{ATK.ConcreteProofGraph.exact\_fields\_iff}).}
@@FIELDS@@
\textbf{Teorema (\lean{FINAL\_ROOT.nonempty\_iff\_campos}).} Composição por \lean{Iff.trans} e quatro \lean{and\_congr Iff.rfl}:
@@NIC@@

\section{Os 14 campos}
{\scriptsize\setlength{\tabcolsep}{3pt}
\begin{longtable}{>{\raggedright}p{1.9cm}>{\raggedright}p{4.4cm}>{\raggedright}p{1.6cm}>{\raggedright}p{1.1cm}>{\raggedright}p{2.4cm}>{\raggedright\arraybackslash}p{4.0cm}}
\toprule
campo & enunciado Lean & registro & OBL & estado no registro & termo no kernel \\
\midrule
\endhead
@@CAMPOS@@
\bottomrule
\end{longtable}}

\section{Resultados incondicionais no kernel}\label{sec:incond}
Cadeias que fecham sem hipótese (registro \texttt{VERIFIED} ou termo de campo), com a evidência do kernel e o \lean{\#print axioms} registrado:

{\scriptsize\setlength{\tabcolsep}{3pt}
\begin{longtable}{>{\raggedright}p{1.3cm}>{\raggedright}p{0.9cm}>{\raggedright}p{3.6cm}>{\raggedright}p{3.4cm}>{\raggedright\arraybackslash}p{7.0cm}}
\toprule
id & linha & enunciado & referência & evidência no kernel \\
\midrule
\endhead
@@FECHAM@@
\bottomrule
\end{longtable}}

\subsection*{Habitantes de campo}
@@HABITANTES@@
\textbf{Transporte verificado.} \lean{ATK.ConcreteProofGraph.modularity\_from\_o7}: \lean{bsdO7} implica \lean{modularidade} (termo \lean{ATK.BSDContinuationBound.modularidade\_of\_refined}). O fecho dedutivo do conjunto inicial não cresce (\lean{closure\_of\_initial}) e o núcleo rígido não é vazio (\lean{not\_empty\_at\_initial}).

\section{Resíduo exato e fechamento condicional}
@@RESTHM@@
Campos do resíduo: @@RESIDUO@@.

\section{As lacunas são as conjecturas}
@@TRES@@
Supor os campos \lean{rh}, \lean{beal} e \lean{pnp} é exatamente supor RH, Beal e $P\neq NP$ sobre os objetos da Mathlib. Por isso nenhum formato auxiliar, registro histórico ou rota condicional pode substituir um termo desses campos.

\section{Refutação}
\lean{FINAL\_ROOT.vazio\_se\_refutado}: se \lean{¬ EnunciadosReais}, então \lean{IsEmpty (FinalRootReal H Y c f pr e)}. No kernel também: \lean{ATK.ClosedMathReal.sem\_lacunas\_se\_refutado}; \lean{ATK.FinalRoot.ns\_depende\_do\_modelo} e \lean{pnp\_depende\_do\_modelo} (os enunciados paramétricos são verdadeiros num modelo e falsos noutro); \lean{ATK.FinalRoot.rota\_contracao\_morta} (o piso logarítmico exclui a rota de contração $D_{2N}\le q\,D_N$ para RH).

@@DN@@

\section{Detalhe por campo: registros, premissas, fontes e commits}\label{sec:det}
@@DETALHE@@

\section{Registro completo das obrigações (Railway)}
Vetor = verdadeiro/falso/coexistente/nada.

{\scriptsize\setlength{\tabcolsep}{3pt}
\begin{longtable}{>{\raggedright}p{0.9cm}>{\raggedright}p{1.1cm}>{\raggedright}p{1.1cm}>{\raggedright}p{2.6cm}>{\raggedright}p{1.6cm}>{\raggedright}p{5.4cm}>{\raggedright\arraybackslash}p{2.6cm}}
\toprule
id & linha & papel & estado & vetor & enunciado Lean & dependências \\
\midrule
\endhead
@@REGISTRO@@
\bottomrule
\end{longtable}}

\section{Divergências de parâmetro e correção exata}\label{sec:div}
São falhas de parâmetro entre fontes, não de matemática:
\begin{itemize}
@@DIVERG@@
\end{itemize}

\section{Rotas condicionais históricas (COND-TERM)}
Rotas registradas cuja conclusão depende de premissas ainda abertas; nenhuma é usada como habitante.

{\scriptsize\setlength{\tabcolsep}{3pt}
\begin{longtable}{>{\raggedright}p{1.3cm}>{\raggedright}p{3.8cm}>{\raggedright}p{2.9cm}>{\raggedright}p{1.0cm}>{\raggedright}p{4.8cm}>{\raggedright\arraybackslash}p{1.4cm}}
\toprule
id & teorema & conclusão & campo & fonte (repo@commit:arquivo:linha) & premissas \\
\midrule
\endhead
@@ROTAS@@
\bottomrule
\end{longtable}}

\section{Cadeia paramétrica}
\lean{ATK.FinalRoot.raiz\_de\_produtores}: \lean{PontesRestantes M} e \lean{Produtores M} dão \lean{Raiz M}; \lean{produtores\_fieis\_de\_raiz}: \lean{Raiz M} devolve os produtores de RH e Beal sem pontes; \lean{verde\_fiel\_iff}: \lean{RH ∧ Beal ⟺ IsEmpty ZeroFora ∧ ExclusaoResidualDescida}, sem hipótese.

\section{Grafo de dependências}
\IfFileExists{FINAL_ROOT.dot.pdf}{\begin{center}\includegraphics[width=\textwidth,height=0.85\textheight,keepaspectratio]{FINAL_ROOT.dot.pdf}\end{center}}{O grafo está em \texttt{FINAL\_ROOT.dot} (renderizar com \texttt{dot -Tpdf}).}

\section{Esqueleto proposicional (FINAL\_ROOT.smt2)}
Cada átomo é uma proposição Lean e cada asserção cita o teorema que a justifica. Avaliação exaustiva (@@SMTN@@ átomos livres, @@SMTM@@ modelos da base):

\begin{longtable}{lll}
\toprule consulta & esperado & obtido \\ \midrule
@@SMTROWS@@
\bottomrule
\end{longtable}

\section{Emaranhamento universal}
\begin{itemize}
@@CAMADAS@@
\end{itemize}

\section{Formatos do pacote}
{\footnotesize\begin{longtable}{>{\raggedright}p{3.6cm}>{\raggedright}p{7.0cm}>{\raggedright}p{3.6cm}>{\raggedright\arraybackslash}p{1.4cm}}
\toprule arquivo & finalidade & papel & existia \\ \midrule
@@FORMATOS@@
\bottomrule
\end{longtable}}
A arquitetura proposta de 230 componentes não foi materializada em arquivos vazios: os equivalentes existentes foram reaproveitados (\texttt{FINAL\_ROOT/}, @@NREC@@ registros; @@NMOD@@ módulos ATK no fecho de imports).

\section{Proveniência e reprodução}
{\footnotesize\begin{longtable}{>{\raggedright}p{7.2cm}>{\raggedright}p{2.2cm}>{\raggedright}p{2.4cm}>{\raggedright\arraybackslash}p{2.2cm}}
\toprule arquivo & blob & último commit & data \\ \midrule
@@PROV@@
\bottomrule
\end{longtable}}
\begin{Verbatim}[fontsize=\footnotesize]
cd atk-kernel && lake exe cache get && lake build FINAL_ROOT
lake env lean FINAL_ROOT/FINAL_ROOT.lean > FINAL_ROOT/FINAL_ROOT.build.log
python3 FINAL_ROOT/FINAL_ROOT.py observe FINAL_ROOT/FINAL_ROOT.build.log
python3 FINAL_ROOT/FINAL_ROOT.py all && python3 FINAL_ROOT/FINAL_ROOT.py check
sha256sum -c atk-kernel/FINAL_ROOT/FINAL_ROOT.sha256     # na raiz do repositório
\end{Verbatim}

\section{Certificação e limitações}
Axiomas permitidos: \lean{propext}, \lean{Classical.choice}, \lean{Quot.sound}. Tokens proibidos no fonte (\lean{sorry}, \lean{admit}, \lean{axiom}, \lean{native\_decide}): @@NFORB@@ ocorrências em \texttt{FINAL\_ROOT.lean} e @@NFORBC@@ nos @@NMOD@@ módulos locais do fecho (auditoria textual; não substitui \lean{\#print axioms}). \texttt{.olean}, \texttt{.ilean} e \texttt{.build.log} só existem depois de \lean{lake build FINAL\_ROOT}; os workflows do GitHub Actions do repositório terminam em \texttt{startup\_failure} desde 2026-11-25. Estado do certificado: \texttt{OPEN}, \texttt{terminal\_certified = false}. Hodge e Yang–Mills continuam indexados por modelos \lean{H}, \lean{Y} sem enunciado real na Mathlib (ligações L3 e L5 \texttt{PARAMETER\_UNRESOLVED}).

\appendix
\section{FINAL\_ROOT.lean (fonte integral)}\label{app:lean}
@@PKGSRC@@

\section{FronteiraDN.lean (fonte integral)}
@@DNSRC@@

\section{Leis registradas}
Registros \texttt{FINAL\_ROOT/LAW-*.json}; enunciado do atlas \texttt{Audit/UNIVERSAL\_LAW\_ATLAS.json}. Estado de todas: \texttt{CONCEPTUAL\_NOT\_KERNEL\_VERIFIED}.

{\scriptsize\setlength{\tabcolsep}{3pt}
\begin{longtable}{>{\raggedright}p{2.0cm}>{\raggedright}p{6.6cm}>{\raggedright}p{1.6cm}>{\raggedright}p{3.4cm}>{\raggedright\arraybackslash}p{3.0cm}}
\toprule
registro & enunciado & campo & escopo & fonte \\
\midrule
\endhead
@@LEIS@@
\bottomrule
\end{longtable}}
\end{document}
"""
    nic = next((d for d in M["pkg_decls"] if d["name"] == "FINAL_ROOT.nonempty_iff_campos"), None)
    def pkg_block(names):
        lines = pkg_src.split("\n")
        out = []
        for n in names:
            d = next((x for x in M["pkg_decls"] if x["name"] == n), None)
            if not d:
                continue
            k = d["line"] - 1
            while k > 0 and lines[k - 1].strip() and not lines[k - 1].startswith(("theorem", "alias", "abbrev", "#")):
                k -= 1
            j = d["line"]
            while j < len(lines) and lines[j].strip():
                j += 1
            out.append("\n".join(lines[k:j]))
        return lean_block("\n\n".join(out))
    rep = {
        "@@DATA@@": tx(M["registro"]["atualizado"] or "—"),
        "@@BASE@@": tx(short(base)), "@@BASEURL@@": f"{GITHUB}/commit/{base}",
        "@@LEAN@@": tx(read(LAKE["toolchain"]).strip().split(":")[-1]),
        "@@MATHLIB@@": tx(short(revs.get("mathlib"))),
        "@@COMTERMO@@": tx(", ".join(M["com_termo"])),
        "@@FRREAL@@": tx(fr.get("fechadas")),
        "@@CLOSED@@": tx((M["registro"]["CLOSED_MATH"] or {}).get("V/F/C/N")),
        "@@OPEN@@": tx((M["registro"]["OPEN_MATH"] or {}).get("V/F/C/N")),
        "@@SPEC@@": lean_block(decl_source("ATK.FinalRootSpec.VerificationSpec", M) + "\n\n" +
                               decl_source("ATK.FinalRootSpec.VERIFIED_INDEX", M) + "\n\n" +
                               decl_source("ATK.FinalRootSpec.FINAL_ROOT", M)),
        "@@SREAL@@": lean_block(decl_source("ATK.FinalRootSpec.SReal", M)),
        "@@LACUNAS@@": lac_block(),
        "@@ALVO@@": lean_block(decl_source("ATK.ClosedMathReal.EnunciadosReais", M) + "\n\n" +
                               decl_source("ATK.ClosedMathReal.ClosedMathRealAlvo", M)),
        "@@EXATO@@": lean_block(decl_source("ATK.FinalRootSpec.final_root_real_nonempty_iff", M)),
        "@@FIELDS@@": lean_block(decl_source("ATK.ConcreteProofGraph.exact_fields_iff", M, 12)),
        "@@NIC@@": pkg_block(["FINAL_ROOT.nonempty_iff_campos"]),
        "@@CAMPOS@@": "\n".join(rows),
        "@@FECHAM@@": "\n".join(fecham_rows),
        "@@HABITANTES@@": "\n".join(hab),
        "@@RESTHM@@": pkg_block(["FINAL_ROOT.campos_de_residuo", "FINAL_ROOT.nonempty_iff_residuo", "FINAL_ROOT.alvo_de_residuo",
                                 "FINAL_ROOT.vazio_se_refutado"]),
        "@@RESIDUO@@": tx(", ".join(M["residuo"])),
        "@@TRES@@": lean_block(decl_source("ATK.ClosedMathReal.tres_lacunas_iff", M)),
        "@@DETALHE@@": "\n\n".join(det),
        "@@REGISTRO@@": "\n".join(reg_rows),
        "@@DIVERG@@": "\n".join(div_items) or r"\item nenhuma",
        "@@ROTAS@@": "\n".join(rotas_rows),
        "@@SMTN@@": str(smt["atomos_livres"]), "@@SMTM@@": str(smt["modelos_da_base"]),
        "@@SMTROWS@@": smt_rows,
        "@@CAMADAS@@": camadas,
        "@@NREC@@": str(len(M["records"])),
        "@@NMOD@@": str(len(M["closure"]["local"])),
        "@@FORMATOS@@": formatos,
        "@@PROV@@": "\n".join(prov_rows),
        "@@NFORB@@": str(len(M["forbidden_pkg"])),
        "@@NFORBC@@": str(len(M["forbidden_closure"])),
        "@@LEIS@@": "\n".join(leis_rows),
        "@@PKGSRC@@": lean_block(pkg_src),
        "@@DN@@": tex_dn(M),
        "@@DNSRC@@": lean_block(read(FRONTEIRA_DN)) if rp(FRONTEIRA_DN).exists() else "",
    }
    tex = lean_macros(tex)
    for k, v in rep.items():
        tex = tex.replace(k, v)
    return tex


def md_link(path: str, line: int | None = None) -> str:
    rel = os.path.relpath(REPO / path, PKG).replace(os.sep, "/")
    return f"[{path}{':' + str(line) if line else ''}]({rel}{'#L' + str(line) if line else ''})"


def gen_md(M: dict) -> str:
    fr = M["registro"]["FINAL_ROOT_real"]
    smt = smt_solve(M)
    L = ["<!-- FINAL_ROOT.md — gerado por FINAL_ROOT.py; editar as fontes e regenerar. -->", "",
         "# FINAL_ROOT", "",
         "Uma única matemática em vários formatos. A autoridade é [`FINAL_ROOT.lean`](FINAL_ROOT.lean); "
         "[`FINAL_ROOT.json`](FINAL_ROOT.json) é o índice; os demais formatos são gerados por "
         "[`FINAL_ROOT.py`](FINAL_ROOT.py) e não substituem nenhum termo do kernel.", "",
         "## Estado", "",
         f"- Tipo terminal: `FINAL_ROOT.FinalRootReal H Y c f pr e` — **sem habitante**.",
         f"- Campos com termo no kernel: **{len(M['com_termo'])}/14** ({', '.join(M['com_termo'])}).",
         f"- Resíduo exato ({len(M['residuo'])}): {', '.join(M['residuo'])}.",
         f"- Registro do Railway (`convergencia.py`): FINAL_ROOT_real **{fr.get('fechadas')}**, "
         f"CLOSED_MATH {(M['registro']['CLOSED_MATH'] or {}).get('V/F/C/N')}, OPEN_MATH {(M['registro']['OPEN_MATH'] or {}).get('V/F/C/N')} "
         f"(sincronizado em {M['registro']['atualizado']}).",
    ]
    if M["divergencia_registro"]:
        L.append(f"- Divergência registro × kernel: {', '.join(M['divergencia_registro'])} tem termo no kernel mas está `sem_registro` em `convergencia.py`; por isso o registro conta 1/14.")
    L += ["- Certificado: `OPEN`, `terminal_certified = false`. O alvo `FINAL_ROOT` ainda não foi compilado.", "",
          "## Cadeia demonstrativa", "",
          "| teorema | enunciado | onde |", "|---|---|---|"]
    keys = ["ATK.FinalRootSpec.final_root_real_nonempty_iff", "ATK.ConcreteProofGraph.exact_fields_iff",
            "ATK.ClosedMathReal.closedMath_real", "ATK.ClosedMathReal.tres_lacunas_iff",
            "ATK.ClosedMathReal.sem_lacunas_se_refutado", "ATK.ConcreteProofGraph.verified_initial",
            "ATK.ConcreteProofGraph.modularity_from_o7", "ATK.ConcreteProofGraph.not_empty_at_initial",
            "ATK.FinalRoot.raiz_de_produtores", "ATK.FinalRoot.rota_contracao_morta"]
    for k in keys:
        cd = next((x for x in M["chain_decls"] if x["nome"] == k), None)
        if cd and cd.get("arquivo"):
            sig = cd["assinatura"].replace("|", "\\|")
            where = f"[{cd['arquivo']}:{cd['linha']}]({cd['link']})" if cd.get("link") else md_link(cd["arquivo"], cd["linha"])
            L.append(f"| `{k}` | `{sig[:220]}` | {where} |")
    L += ["", "Composições novas em `FINAL_ROOT.lean`:", ""]
    for d in M["pkg_decls"]:
        if d["kind"] == "theorem":
            L.append(f"- `{d['name']}` ({md_link(CHAIN['pacote'], d['line'])}): {d['doc'] or ''}")
    L += ["", "## Os 14 campos", "",
          "| # | campo | enunciado Lean | registro | estado | OBL | SIG | CERT | leis | termo no kernel |",
          "|---|---|---|---|---|---|---|---|---|---|"]
    for c in M["campos"]:
        obl = c["registro_OBL"]
        t = c["termo_kernel"]
        L.append("| " + " | ".join([
            str(c["ordem"]), f"`{c['campo']}`", f"`{c['enunciado_lean']}`", c["obrigacao_registro"],
            c["estado_registro"] or "—",
            f"[{obl['id']}](../../{obl['path']})" if obl else "—",
            f"[{c['registro_SIG']}](../../FINAL_ROOT/{c['registro_SIG']}.json)" if c["registro_SIG"] else "—",
            f"[{c['registro_CERT']}](../../FINAL_ROOT/{c['registro_CERT']}.json)" if c["registro_CERT"] else "—",
            str(len(c["leis"])),
            (f"`{t['termo']}` ({md_link(t['arquivo'], t['linha'])})" if t else "aberto")]) + " |")
    L += ["", "## Resultados incondicionais no kernel", "",
          "| id | linha | enunciado | referência | evidência no kernel |", "|---|---|---|---|---|"]
    for f in M["fecham"]:
        evs = "; ".join(f"`{e['teorema']}`" + (f" ([{e['arquivo']}:{e.get('linha') or ''}]({e['link']}))" if e.get("link") else "")
                        + (f" — {', '.join(e['axiomas'])}" if e.get("axiomas") else "") for e in f["evidencia_kernel"])
        L.append(f"| `{f['id']}` | {f.get('linha') or ''} | `{f['enunciado_lean']}` | {(f.get('referencia') or '—').replace('|', '/')[:160]} | {evs} |")
    dn = M["dn"]
    nm = dn.get("numerica") or {}
    L += ["", "## Fronteira de D_N (campo rh)", "",
          f"Módulo [`FronteiraDN.lean`](FronteiraDN.lean) (alvo `{dn['alvo_lake']}`). Normalização do kernel: D₁ = 1 − (1 − γ)²/(log 2π − γ). Nenhum resultado abaixo prova D_N → 0.", "",
          "| nome | alvo no kernel | enunciado |", "|---|---|---|"]
    for d in dn["declaracoes"]:
        loc = f" ([{(d['alvo_arquivo'] or '').split('/')[-1]}:{d['alvo_linha']}]({d['link']}))" if d.get("link") else ""
        L.append(f"| `{d['nome'].split('.')[-1]}` | `{d['alvo'] or ('(novo)' if d['novo'] else '—')}`{loc} | `{(d['alvo_assinatura'] or '').replace('|', '/')[:260]}` |")
    if nm.get("tabela"):
        L += ["", f"Números de `{nm['fonte']}` ({nm['gerador_original']}), recalculados com {nm['precisao_de_trabalho_digitos']} dígitos; {nm['certificacao']}.", "",
              f"- D₁: forma fechada {nm['D1_forma_fechada']} · CSV {nm['D1_csv']} · diferença {nm['D1_diferenca']}",
              f"- G₁₁ = s₁ = {nm['G11_csv']} = log 2π − γ (diferença {nm['G11_diferenca']}); u₁² = {nm['u1_quadrado']} = (1 − γ)²",
              f"- Monotonia: {nm['violacoes_de_monotonia']} violações; pivôs de Schur positivos (mínimo {nm['pivo_schur_minimo']})",
              f"- ∑_{{N=2}}^{{{nm['N_max']}}} u_N²/s_N = {nm['soma_u2_sobre_s_de_2_a_Nmax']}; alvo (D_N → 0): D₁ = {nm['alvo_soma_infinita_D1']}",
              f"- D_{nm['N_max']}·ln(N+2) = {nm['D_Nmax_ln_Nmax_mais_2']}; 2 + γ − ln 4π = {nm['constante_2_mais_gamma_menos_ln_4pi']} (evidência, não prova)", "",
              "| N | D_N | T_N | Φ_N | 1 − D_N | D_N ln(N+2) |", "|---|---|---|---|---|---|"]
        for r in nm["tabela"]:
            L.append(f"| {r['N']} | {r['D_N']} | {r['T_N']} | {r['Phi_N']} | {r['captura']} | {r['D_N_ln_N_mais_2']} |")
        L += ["", "| k | 2^k | E_k | β_k | (k+2)β_k | ∑_{j<k} β_j |", "|---|---|---|---|---|---|"]
        for r in nm["diadica"]:
            L.append(f"| {r['k']} | {r['N']} | {r['E_k']} | {r.get('beta_k', '—')} | {r.get('k_mais_2_vezes_beta', '—')} | {r['soma_beta_ate_k']} |")
        mh, md = nm["minorante_harmonica_por_passo"], nm["minorante_diadica"]
        L += ["", f"- Minorante harmônica por passo: vale em {mh['vale_em']} de {mh['de']} passos; primeira falha em n = {mh['primeira_falha_n']}.",
              f"- Minorante diádica: (k+2)β_k ∈ [{md['minimo']}, {md['maximo']}] para k ≤ {md['k_ate']}; {md['leitura']}."]
    tp = dn.get("teste_de_propostas_externas")
    if tp:
        L += ["", "### Teste das propostas: expansão em potências e sistema bilateral", "", f"Proposta: {tp['ansatz']}.", ""]
        L += [f"- {x}" for x in tp["kernel"]] + [f"- **Conclusão formal**: {tp['conclusao_formal']}", "",
              "| N | D_N | N·D_N | D_N·ln N | N(D_N − D_{N+1}) | D_N + N(D_N − D_{N+1}) |", "|---|---|---|---|---|---|"]
        for r in tp["amostras"]:
            L.append(f"| {r['N']} | {r['D_N']} | {r['N_vezes_D_N']} | {r['D_N_ln_N']} | {r['N_vezes_D_N_menos_D_N_mais_1']} | {r['R_N_discreto']} |")
        a, b, e = tp["ajuste_potencias_200_a_Nmax"], tp["ajuste_log_200_a_Nmax"], tp["extrapolacao_de_200_800_para_Nmax"]
        L += ["", f"- Ajuste potências: c₀ = {a['c0']}, c₁ = {a['c1']}, c₂ = {a['c2']} (erro máx. {a['erro_max']}); ajuste log: a = {b['a']}, b = {b['b']} (erro máx. {b['erro_max']}).",
              f"- Extrapolação [200, 800] → N = {nm.get('N_max')}: real {e['real']}, potências {e['potencias']}, log {e['log']}. {tp['leitura_numerica']}"]
        L += [f"- {x}" for x in tp["sistema_bilateral"]] + [f"- {tp[k]}" for k in ("algebra_de_zeros_e_infinitos", "lhopital_de_potencias", "residuo_reindexado", "rota_multiescala", "closure_calculus")]
    po = dn.get("parametros_de_ordem")
    if po:
        L += ["", "### Parâmetros de ordem do resíduo concreto", "", f"Modelo {po['modelo']}.", "",
              f"- **p = {po['p']['valor']}**: {po['p']['kernel']}. Dados log₂(D_N/D_2N): " + ", ".join(f"N={r['N']}: {r['log2_D_N_sobre_D_2N']}" for r in po["p"]["dados_ordem_diadica"])
              + f"; média de Λ_n em [{po['p']['media_Lambda_n']['de']}, {po['p']['media_Lambda_n']['ate']}] = {po['p']['media_Lambda_n']['valor']}.",
              f"- **q**: {po['q']['valor']}. Dados log₂(D_N/D_N²): " + ", ".join(f"N={r['N']}: {r['log2_D_N_sobre_D_N2']}" for r in po["q"]["dados_ordem_quadrado"])
              + f" (faixa N ≥ 10: {po['q']['faixa_N_ge_10'][0]} a {po['q']['faixa_N_ge_10'][1]}).",
              f"- Fonte externa: `{po['fonte_externa']['arquivo']}` @ {po['fonte_externa']['commit'][:10]} — {po['fonte_externa']['estado']}."]
    dl = dn.get("destinos_dos_limites")
    if dl:
        L += ["", "### Destinos dos limites com zeros e infinitos parametrizados", "",
              f"Parametrização {dl['parametrizacao']}; extensão {dl['extensao']}.", "",
              "| forma | x(t) | destino | lim D(x) | equação lim D = 0 |", "|---|---|---|---|---|"]
        for r in dl["tabela"]:
            L.append(f"| {r['forma']} | {r['x_em_t']} | {r['destino_de_x']} | {r['lim_D']} | {r['equacao_lim_D_igual_0']} |")
        L += ["", f"- {dl['generalizacao']}", f"- {dl['derivada']}", f"- {dl['conclusao']}"]
    eq = dn.get("escala_quadrado")
    if eq:
        L += ["", f"### Escala do quadrado ({eq['kernel']})", "",
              f"D_{{N²}}/D_N para N = {eq['N_de']}..{eq['N_ate']}: entre {eq['minimo']} e {eq['maximo']}" + (f" (N ≥ 10: {eq['minimo_N_ge_10']} a {eq['maximo_N_ge_10']})" if eq.get("minimo_N_ge_10") else "") + f". {eq['leitura']}", "",
              "| t | N = t, t², t⁴, … | α_k |", "|---|---|---|"]
        for c in eq["cadeias_t"]:
            L.append(f"| {c['t']} | {', '.join(map(str, c['N']))} | {', '.join(c['alpha']) or '—'} |")
    if dn.get("correcoes_ao_texto_externo"):
        L += ["", "Correções ao texto externo:", ""] + [f"- {x}" for x in dn["correcoes_ao_texto_externo"]]
    L += ["", "## Divergências de parâmetro (correção exata proposta, não aplicada)", ""]
    for dv in M["divergencias"]:
        if dv["tipo"] == "MAPEAMENTO_CAMPO_OBRIGACAO":
            L.append(f"- `{dv['campo']}`: `convergencia.py` usa `{dv['convergencia_py']}`, `registro_unico.py` usa `{dv['registro_unico_py']}`.")
        elif dv["tipo"] == "TERMO_NO_KERNEL_E_REGISTRO_NAO_VERIFICADO":
            L.append(f"- `{dv['campo']}`: termo `{dv['termo']}` no kernel ({md_link(dv['arquivo'], dv['linha'])}), obrigação `{dv['obrigacao']}` em `{dv['estado_registro']}`. Correção: "
                     + "; ".join(dv["correcao_exata_proposta"]) + ".")
        else:
            L.append(f"- `{dv['campo']}`: {dv['OBL']} ainda `{dv['status_OBL']}`; termo atual `{dv['termo_atual']}`.")
    L += ["", "## Detalhe por campo", ""]
    for c in M["campos"]:
        d = M["detalhe"][c["campo"]]
        L.append(f"### {c['ordem']}. `{c['campo']}` — `{c['enunciado_lean']}`")
        L.append("")
        L.append(f"- Registro `{c['obrigacao_registro']}` ({c['estado_registro'] or '—'}): {d['registro']['referencia'] or '—'}")
        if d["registro"]["dependencias"]:
            L.append(f"- Dependências: {', '.join(d['registro']['dependencias'])}; parâmetros: {', '.join(d['registro']['parametros'] or []) or '—'}")
        if d["registro"]["certificado_exigido"]:
            L.append(f"- Certificado exigido: {d['registro']['certificado_exigido']}")
        if d["OBL"]:
            fo = d["fonte_original"] or {}
            L.append(f"- {d['OBL']} ({d['nome']}, `{d['status_OBL']}`): fonte original " + (f"[{fo.get('path')}@{(fo.get('commit') or '')[:10]}]({fo['link']})" if fo.get("link") else "—"))
        for pm in d["premissas"]:
            fo = pm["fonte"] or {}
            L.append(f"- Premissa {pm['id']}: `{pm['status']}`" + (f" — `{pm['enunciado']}`" if pm.get("enunciado") else "")
                     + (f"; fonte [{fo.get('repo','').split('/')[-1]}@{(fo.get('commit') or '')[:10]}:{fo.get('path')}{':' + str(fo['linha']) if fo.get('linha') else ''}]({fo['link']})" if fo.get("link") else ""))
        if d["cadeia_certificada"]:
            cc = d["cadeia_certificada"]
            L.append(f"- Cadeia certificada (histórica): `{cc['declaracao']}` em [{cc['arquivo']}:{cc['linha']}@{(cc['commit'] or '')[:10]}]({cc['link']}); axiomas {', '.join(cc['print_axioms'] or [])}; `{cc['status']}`")
        t = c["termo_kernel"]
        L.append(f"- **Termo no kernel**: " + (f"`{t['termo']}` ({md_link(t['arquivo'], t['linha'])}) → `{t['teorema_pacote']}`" if t else "nenhum (resíduo)"))
        L.append("")
    L += ["## Rotas condicionais históricas", "", "| id | teorema | conclusão | campo | fonte | premissas |", "|---|---|---|---|---|---|"]
    for r in M["rotas"]:
        fo = r["fonte"] or {}
        L.append(f"| {r['id']} | `{r['teorema']}` | `{r['conclusao']}` | {', '.join(r['campos']) or '—'} | "
                 + (f"[{fo.get('repo','').split('/')[-1]}@{(fo.get('commit') or '')[:10]}:{fo.get('path')}:{fo.get('linha')}]({fo['link']})" if fo.get("link") else "—")
                 + f" | {len(r['premissas'])} |")
    L += ["", "## Prova e refutação no esqueleto proposicional", "",
          f"[`FINAL_ROOT.smt2`](FINAL_ROOT.smt2): {smt['atomos_livres']} átomos livres, {smt['modelos_da_base']} modelos da base.", "",
          "| consulta | esperado | obtido |", "|---|---|---|"]
    for k, v in smt["consultas"].items():
        L.append(f"| `{k}` | {v['esperado']} | {v['obtido']} |")
    L += ["", "## Emaranhamento universal", ""]
    for n, a in LAYERS(M):
        L.append(f"- **{n}**: " + "; ".join(a))
    L += ["", "## Leis registradas", "", "| registro | enunciado (atlas) | campo | escopo | fonte |", "|---|---|---|---|---|"]
    for l in M["leis"]:
        fo = l["fonte"]
        L.append(f"| {l['id']} | {(l['enunciado'] or '—').replace('|', '/')} | {l['campo'] or '—'} | `{l['escopo'] or '—'}` | "
                 + (f"[{(fo.get('arquivo') or '').split('/')[-1]}:{fo.get('linha')}]({fo['link']})" if fo.get("link") else "—") + " |")
    L += ["", "## Leis por família", "", "| família | registros | campos ligados |", "|---|---|---|"]
    for fam, ids in sorted(M["law_families"].items()):
        obls = sorted({c["campo"] for c in M["campos"] if any(i in c["leis"] for i in ids)})
        L.append(f"| `{fam}` | {len(ids)} | {', '.join(obls) or '—'} |")
    L += ["", "## Formatos", "", "| arquivo | finalidade | papel | existia no main |", "|---|---|---|---|"]
    for f in formatos_table():
        L.append(f"| `{f['arquivo']}` | {f['finalidade']} | {f['papel']} | {'sim' if f['existia_em_main'] else 'não'} |")
    L += ["", "## Reprodução", "", "```bash",
          "cd atk-kernel && lake exe cache get && lake build FINAL_ROOT",
          "lake env lean FINAL_ROOT/FINAL_ROOT.lean > FINAL_ROOT/FINAL_ROOT.build.log",
          "python3 FINAL_ROOT/FINAL_ROOT.py observe FINAL_ROOT/FINAL_ROOT.build.log",
          "python3 FINAL_ROOT/FINAL_ROOT.py all && python3 FINAL_ROOT/FINAL_ROOT.py check", "```", ""]
    return "\n".join(L)


# ----------------------------------------------------------------------------------------------
# comandos


def render_all(M: dict) -> dict[str, str]:
    return {
        "FINAL_ROOT.json": dump_json(gen_index_json(M)),
        "FINAL_ROOT.dependencies.json": dump_json(gen_dependencies_json(M)),
        "FINAL_ROOT.witnesses.json": dump_json(gen_witnesses_json(M)),
        "FINAL_ROOT.axioms.json": dump_json(gen_axioms_json(M)),
        "FINAL_ROOT.certificate.json": dump_json(gen_certificate_json(M)),
        "FINAL_ROOT.provenance.json": dump_json(gen_provenance_json(M)),
        "FINAL_ROOT.dot": gen_dot(M),
        "FINAL_ROOT.smt2": gen_smt2(M),
        "FINAL_ROOT.toml": gen_toml(M),
        "FINAL_ROOT.yaml": gen_yaml(M),
        "FINAL_ROOT.tex": gen_tex(M),
        "FINAL_ROOT.md": gen_md(M),
    }


MD_INICIO = "<!-- FINAL_ROOT.py: início do adendo gerado -->"
MD_FIM = "<!-- FINAL_ROOT.py: fim do adendo gerado -->"


def render_root(M: dict) -> dict[str, str]:
    """Adendos nos arquivos FINAL_ROOT da raiz do repositório (índice antigo e nota antiga)."""
    out = {}
    pj = rp("FINAL_ROOT.json")
    if pj.exists():
        raw = pj.read_text(encoding="utf-8")
        d = json.loads(raw)
        d["formatos_sincronizados"] = {
            "pacote": "atk-kernel/FINAL_ROOT/",
            "autoridade": CHAIN["pacote"], "indice": "atk-kernel/FINAL_ROOT/FINAL_ROOT.json",
            "raiz_lean": "FINAL_ROOT.FinalRootReal", "criterio_exato": "FINAL_ROOT.nonempty_iff_campos",
            "campos_com_termo_no_kernel": f"{len(M['com_termo'])}/14", "residuo": M["residuo"],
            "habitante_terminal": False, "terminal_certified": False,
            "registro_FINAL_ROOT_real": M["registro"]["FINAL_ROOT_real"].get("fechadas"),
            "gerado_por": GERADOR["comando"]}
        text = json.dumps(d, ensure_ascii=False, indent=2)
        out["FINAL_ROOT.json"] = text + ("\n" if raw.endswith("\n") else "")
    pm = rp("FINAL_ROOT.md")
    if pm.exists():
        raw = pm.read_text(encoding="utf-8")
        if MD_INICIO in raw:
            raw = raw[:raw.index(MD_INICIO)].rstrip("\n") + "\n"
        add = [MD_INICIO, "", "## Pacote de formatos sincronizados (atk-kernel/FINAL_ROOT/)", "",
               "O texto acima é histórico e não reflete o estado atual. Estado calculado a partir do kernel:", "",
               f"- Tipo terminal: `FINAL_ROOT.FinalRootReal H Y c f pr e` — sem habitante; `terminal_certified = false`.",
               f"- Campos com termo no kernel: {len(M['com_termo'])}/14 ({', '.join(M['com_termo'])}); resíduo: {', '.join(M['residuo'])}.",
               f"- OPEN_MATH no registro: {(M['registro']['OPEN_MATH'] or {}).get('V/F/C/N')}; FINAL_ROOT_real {M['registro']['FINAL_ROOT_real'].get('fechadas')}.",
               "- Fonte formal: [atk-kernel/FINAL_ROOT/FINAL_ROOT.lean](atk-kernel/FINAL_ROOT/FINAL_ROOT.lean); índice: "
               "[atk-kernel/FINAL_ROOT/FINAL_ROOT.json](atk-kernel/FINAL_ROOT/FINAL_ROOT.json); documento: "
               "[atk-kernel/FINAL_ROOT/FINAL_ROOT.md](atk-kernel/FINAL_ROOT/FINAL_ROOT.md), [PDF](atk-kernel/FINAL_ROOT/FINAL_ROOT.pdf).",
               "", MD_FIM, ""]
        out["FINAL_ROOT.md"] = raw.rstrip("\n") + "\n\n" + "\n".join(add)
    return out


def cmd_generate() -> int:
    M = build_model()
    for name, text in render_all(M).items():
        (PKG / name).write_text(text, encoding="utf-8")
        print("escrito", name)
    for name, text in render_root(M).items():
        rp(name).write_text(text, encoding="utf-8")
        print("escrito (raiz)", name)
    return 0


def cmd_pdf() -> int:
    if not shutil.which("xelatex"):
        print("xelatex ausente", file=sys.stderr)
        return 1
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copy(PKG / "FINAL_ROOT.tex", tmp)
        if shutil.which("dot"):
            subprocess.run(["dot", "-Tpdf", str(PKG / "FINAL_ROOT.dot"), "-o", os.path.join(tmp, "FINAL_ROOT.dot.pdf")], check=True)
        env = dict(os.environ, SOURCE_DATE_EPOCH=os.environ.get("SOURCE_DATE_EPOCH", "1798416000"))
        for _ in range(2):
            r = subprocess.run(["xelatex", "-interaction=nonstopmode", "-halt-on-error", "FINAL_ROOT.tex"],
                               cwd=tmp, capture_output=True, text=True, env=env)
            if r.returncode != 0:
                print(r.stdout[-4000:], file=sys.stderr)
                return r.returncode
        shutil.copy(os.path.join(tmp, "FINAL_ROOT.pdf"), PKG / "FINAL_ROOT.pdf")
    print("escrito FINAL_ROOT.pdf")
    return 0


def sha256_targets() -> list[str]:
    pkg = sorted(str(p.relative_to(REPO)).replace(os.sep, "/") for p in PKG.iterdir()
                 if p.is_file() and p.name != "FINAL_ROOT.sha256" and not p.name.startswith("."))
    srcs = [p for p in list(CHAIN.values()) + list(LAKE.values()) + [DN_CSV] if p not in pkg]
    return pkg + srcs


def render_sha256() -> str:
    lines = ["# FINAL_ROOT.sha256 — gerado por FINAL_ROOT.py. Conferir na raiz do repositório:",
             "#   sha256sum -c atk-kernel/FINAL_ROOT/FINAL_ROOT.sha256"]
    lines += [f"{sha256_file(p)}  {p}" for p in sha256_targets() if rp(p).exists()]
    return "\n".join(lines) + "\n"


def cmd_sha256() -> int:
    (PKG / "FINAL_ROOT.sha256").write_text(render_sha256(), encoding="utf-8")
    print("escrito FINAL_ROOT.sha256")
    return 0


def cmd_check() -> int:
    M = build_model()
    ok = True
    for name, text in render_all(M).items():
        p = PKG / name
        cur = p.read_text(encoding="utf-8") if p.exists() else None
        same = cur == text
        ok &= same
        print(("OK      " if same else "DIVERGE ") + name)
    for name, text in render_root(M).items():
        same = rp(name).read_text(encoding="utf-8") == text
        ok &= same
        print(("OK      " if same else "DIVERGE ") + "(raiz) " + name)
    sha_cur = (PKG / "FINAL_ROOT.sha256").read_text(encoding="utf-8") if (PKG / "FINAL_ROOT.sha256").exists() else None
    same = sha_cur == render_sha256()
    ok &= same
    print(("OK      " if same else "DIVERGE ") + "FINAL_ROOT.sha256")
    smt = smt_solve(M)
    for k, v in smt["consultas"].items():
        ok &= v["confere"]
        print(("OK      " if v["confere"] else "FALHA   ") + f"smt {k}: esperado {v['esperado']}, obtido {v['obtido']}")
    if M["unresolved"]:
        ok = False
        print("FALHA   nomes ATK não encontrados nas fontes:", ", ".join(M["unresolved"]))
    else:
        print("OK      todos os nomes ATK citados em FINAL_ROOT.lean existem nas fontes")
    if M["forbidden_pkg"]:
        ok = False
        print("FALHA   tokens proibidos em FINAL_ROOT.lean:", M["forbidden_pkg"])
    else:
        print("OK      FINAL_ROOT.lean sem sorry/admit/axiom/native_decide")
    if M["fora_do_fecho"]:
        ok = False
        print("FALHA   nomes citados fora do fecho de imports de FINAL_ROOT.lean:", ", ".join(M["fora_do_fecho"]))
    else:
        print("OK      todos os nomes citados estão no fecho de imports")
    dn = M["dn"]
    if dn.get("nomes_nao_encontrados") or dn.get("nomes_fora_do_fecho") or dn.get("tokens_proibidos"):
        ok = False
        print("FALHA   FronteiraDN.lean:", dn.get("nomes_nao_encontrados"), dn.get("nomes_fora_do_fecho"), dn.get("tokens_proibidos"))
    else:
        print("OK      FronteiraDN.lean: nomes existem, estão no fecho de imports, sem tokens proibidos")
    missing = [cd["nome"] for cd in M["chain_decls"] if not cd["encontrado"]]
    if missing:
        ok = False
        print("FALHA   declarações da cadeia não encontradas:", ", ".join(missing))
    print("RESULTADO", "OK" if ok else "FALHA")
    return 0 if ok else 1


def cmd_observe(log: str) -> int:
    text = Path(log).read_text(encoding="utf-8", errors="replace")
    target = PKG / "FINAL_ROOT.build.log"
    if Path(log).resolve() != target.resolve():
        target.write_text(text, encoding="utf-8")
    res = parse_build_log(text)
    print(json.dumps(res, ensure_ascii=False, indent=2))
    return cmd_generate()


def cmd_estado() -> int:
    M = build_model()
    print(json.dumps({"campos_com_termo": f"{len(M['com_termo'])}/14", "com_termo": M["com_termo"],
                      "residuo": M["residuo"], "registro_FINAL_ROOT_real": M["registro"]["FINAL_ROOT_real"].get("fechadas"),
                      "divergencia_registro": M["divergencia_registro"], "habitante_terminal": False},
                     ensure_ascii=False, indent=2))
    return 0


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("comando", choices=["generate", "pdf", "sha256", "all", "check", "observe", "estado"])
    ap.add_argument("log", nargs="?")
    a = ap.parse_args(argv)
    if a.comando == "generate":
        return cmd_generate()
    if a.comando == "pdf":
        return cmd_pdf()
    if a.comando == "sha256":
        return cmd_sha256()
    if a.comando == "all":
        return cmd_generate() or cmd_pdf() or cmd_generate() or cmd_sha256()
    if a.comando == "check":
        return cmd_check()
    if a.comando == "observe":
        if not a.log:
            ap.error("observe exige o caminho do log")
        return cmd_observe(a.log)
    return cmd_estado()


if __name__ == "__main__":
    sys.exit(main())
