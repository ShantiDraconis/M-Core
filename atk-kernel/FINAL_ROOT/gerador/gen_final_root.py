#!/usr/bin/env python3
"""Gerador do pacote FINAL_ROOT (atk-kernel/FINAL_ROOT/).

Fonte canônica: FINAL_ROOT.lean. Este script só deriva formatos; não decide estados.

Uso (a partir de atk-kernel/):
  python3 FINAL_ROOT/gerador/gen_final_root.py build    # lake build FINAL_ROOT → FINAL_ROOT.build.log, .olean, .ilean
  python3 FINAL_ROOT/gerador/gen_final_root.py export   # lake env lean FINAL_ROOT.lean com FINAL_ROOT_EXPORT → gerador/lean-export.json
  python3 FINAL_ROOT/gerador/gen_final_root.py gen      # json, dependencies, witnesses, axioms, certificate, dot, md, tex, toml, yaml, smt2, provenance
  python3 FINAL_ROOT/gerador/gen_final_root.py subelos  # registro/SUBELOS_*.json → bloco gerado em FINAL_ROOT.lean (nomes checados pelo Lean)
  python3 FINAL_ROOT/gerador/gen_final_root.py pdf      # xelatex FINAL_ROOT.tex → FINAL_ROOT.pdf
  python3 FINAL_ROOT/gerador/gen_final_root.py sha      # FINAL_ROOT.sha256
  python3 FINAL_ROOT/gerador/gen_final_root.py all      # export, gen, pdf, sha (não recompila se o .olean existir)

Regras: sem NULL (listas vazias e strings explícitas no lugar); CLOSED_MATH só com
certificado_no_kernel = true vindo da auditoria do próprio Lean; nenhum formato auxiliar
substitui um habitante.
"""
import datetime
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

PKG = Path(__file__).resolve().parent.parent          # atk-kernel/FINAL_ROOT
KERNEL = PKG.parent                                    # atk-kernel
REPO = KERNEL.parent
GER = PKG / "gerador"
EXPORT = GER / "lean-export.json"
REPO_URL = "https://github.com/ShantiDraconis/M-Core"
PROBLEMAS = ["GLOBAL", "RH", "PNP", "NS", "YM", "BSD", "Hodge", "Beal"]
NOME_PROBLEMA = {"GLOBAL": "Núcleo terminal", "RH": "Hipótese de Riemann", "PNP": "P vs NP",
                 "NS": "Navier–Stokes", "YM": "Yang–Mills", "BSD": "Birch–Swinnerton-Dyer",
                 "Hodge": "Conjectura de Hodge", "Beal": "Conjectura de Beal"}
ESTADOS = ["OPEN_MATH", "PARAMETER_UNRESOLVED", "WITNESS_REQUIRED", "PROOF_REQUIRED",
           "VERIFICATION_REQUIRED", "REFUTED", "VERIFIED", "CLOSED_MATH", "CONVERGING", "CLOSED_FDE"]
FECHA = {"VERIFIED", "CLOSED_MATH", "REFUTED", "CLOSED_FDE"}
PRE_EXISTENTES = ["FINAL_ROOT.json", "FINAL_ROOT.axioms.json", "FINAL_ROOT.certificate.json",
                  "FINAL_ROOT.dependencies.json", "FINAL_ROOT.witnesses.json", "FINAL_ROOT.provenance.json"]
# Commit em que os seis arquivos acima entraram no main (Draconis, 22/12/2026 23:31 UTC).
COMMIT_PACOTE_ANTERIOR = "2fc4bca5"


def sh(cmd, cwd=KERNEL, env=None, check=True):
    r = subprocess.run(cmd, cwd=cwd, env=env, shell=True, capture_output=True, text=True)
    if check and r.returncode != 0:
        sys.stderr.write(r.stdout + r.stderr)
        raise SystemExit(f"falhou: {cmd}")
    return r


def git(args):
    return sh(f"git {args}", cwd=REPO, check=False).stdout.strip()


def sha256(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def toolchain():
    return (KERNEL / "lean-toolchain").read_text().strip()


def mathlib_rev():
    man = json.loads((KERNEL / "lake-manifest.json").read_text())
    for p in man.get("packages", []):
        if p.get("name") == "mathlib":
            return p.get("rev", "desconhecida")
    return "desconhecida"


def base_commit():
    return os.environ.get("FINAL_ROOT_BASE") or git("rev-parse HEAD")


def modulo_path(mod: str) -> str:
    if mod == "FINAL_ROOT":
        return "atk-kernel/FINAL_ROOT/FINAL_ROOT.lean"
    return "atk-kernel/" + mod.replace(".", "/") + ".lean"


def link(mod: str, linha: int, commit: str) -> str:
    ref = "main" if mod == "FINAL_ROOT" else commit
    frag = f"#L{linha}" if linha else ""
    return f"{REPO_URL}/blob/{ref}/{modulo_path(mod)}{frag}"


def anterior(nome):
    """Conteúdo do arquivo pré-existente no commit COMMIT_PACOTE_ANTERIOR (aditamento, não substituição)."""
    out = sh(f"git show {COMMIT_PACOTE_ANTERIOR}:atk-kernel/FINAL_ROOT/{nome}", cwd=REPO, check=False)
    if out.returncode != 0:
        return {"ausente_em": COMMIT_PACOTE_ANTERIOR}
    try:
        return json.loads(out.stdout)
    except json.JSONDecodeError:
        return {"texto": out.stdout}


def dump(nome, obj):
    (PKG / nome).write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def assert_sem_null(obj, caminho="$"):
    if obj is None:
        raise SystemExit(f"NULL proibido em {caminho}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_sem_null(v, f"{caminho}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_sem_null(v, f"{caminho}[{i}]")


# ---------------------------------------------------------------- build / export

def cmd_build():
    log = PKG / "FINAL_ROOT.build.log"
    olean = KERNEL / ".lake/build/lib/lean/FINAL_ROOT.olean"
    r = sh("lake build FINAL_ROOT", check=False)
    cabec = (f"# lake build FINAL_ROOT\n# data: {datetime.datetime.now(datetime.timezone.utc).replace(tzinfo=None).isoformat()}Z\n"
             f"# commit: {base_commit()}\n# toolchain: {toolchain()}\n# mathlib: {mathlib_rev()}\n"
             f"# rc: {r.returncode}\n")
    linhas = [l for l in (r.stdout + r.stderr).splitlines() if "FINAL_ROOT" in l or "error" in l.lower()
              or l.startswith("Build completed") or "warning" in l.lower()]
    log.write_text(cabec + "\n".join(linhas) + "\n", encoding="utf-8")
    if r.returncode != 0:
        raise SystemExit("build falhou; ver FINAL_ROOT.build.log")
    for ext in ("olean", "ilean"):
        shutil.copy2(KERNEL / f".lake/build/lib/lean/FINAL_ROOT.{ext}", PKG / f"FINAL_ROOT.{ext}")
    print("build ok:", olean)


MODEXP = GER / "modulos-export"
MODDIR = PKG / "modulos"
NAO_COMPILADOS = {
    "HerancaRH": ("atk-kernel/ATK/HerancaRH.lean",
                  "importa a prova externa grh-lean (módulo Main); pela regra do titular, prova externa só como "
                  "referência e fora das cadeias de fechamento; não compilado neste pacote"),
    "ClosureCalculus": ("lean/MCore/ClosureCalculus.lean",
                        "projeto raiz (lean-toolchain v4.19.0, Mathlib v4.19.0, `import Mathlib` inteiro); "
                        "não compilado neste ambiente (atk-kernel usa Lean 4.35.0)"),
}


def cmd_export():
    MODEXP.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, FINAL_ROOT_EXPORT=str(EXPORT), FINAL_ROOT_MODULOS_EXPORT=str(MODEXP))
    r = sh("lake env lean FINAL_ROOT/FINAL_ROOT.lean", env=env, check=False)
    log = PKG / "FINAL_ROOT.build.log"
    with open(log, "a", encoding="utf-8") as f:
        f.write(f"\n# lake env lean FINAL_ROOT/FINAL_ROOT.lean (exportação; rc {r.returncode})\n")
        f.write(r.stdout + r.stderr)
    if r.returncode != 0:
        sys.stderr.write(r.stdout + r.stderr)
        raise SystemExit("exportação falhou")
    print("export ok:", EXPORT)
    return r.stdout


def print_axioms_saida():
    """Linhas `'X' depends on axioms: [...]` do log (saída real de #print axioms)."""
    log = PKG / "FINAL_ROOT.build.log"
    res = {}
    if log.exists():
        for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log.read_text(encoding="utf-8")):
            res[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
        for m in re.finditer(r"'([^']+)' does not depend on any axioms", log.read_text(encoding="utf-8")):
            res[m.group(1)] = []
    return res


# ---------------------------------------------------------------- gen

def carregar():
    if not EXPORT.exists():
        raise SystemExit("rode `export` antes (precisa do build)")
    ex = json.loads(EXPORT.read_text(encoding="utf-8"))
    commit = base_commit()
    decls = {d["nome"]: d for d in ex["declaracoes"]}
    for d in decls.values():
        d["arquivo"] = modulo_path(d["modulo"])
        d["url"] = link(d["modulo"], d["linha"], commit)
    elos = ex["elos"]
    por_id = {e["id"]: e for e in elos}
    # famílias de subelos (ids w_X.Fk) entram no fecho de w_X (aresta derivada, marcada)
    for e in elos:
        m = re.fullmatch(r"(w_[A-Za-z]+)\.F\d+", e["id"])
        e.setdefault("depende_subelos", [])
        if m and m.group(1) in por_id:
            por_id[m.group(1)].setdefault("depende_subelos", []).append(e["id"])
    for e in elos:
        for f in e["depende_subelos"]:
            if f not in e["depende"]:
                e["depende"] = e["depende"] + [f]
    dependentes = {e["id"]: [] for e in elos}
    for e in elos:
        for d in e["depende"]:
            dependentes[d].append(e["id"])
    for e in elos:
        e["dependentes"] = dependentes[e["id"]]
        d = decls[e["nome"]]
        e["arquivo"], e["linha"], e["url"], e["modulo"] = d["arquivo"], d["linha"], d["url"], d["modulo"]
        e["commit"] = "main" if d["modulo"] == "FINAL_ROOT" else commit
        if e["estado"] == "CLOSED_MATH" and not e["certificado_no_kernel"]:
            raise SystemExit(f"{e['id']}: CLOSED_MATH sem certificado do kernel")
    return ex, decls, elos, por_id, commit


def fecho(por_id, i, campo="depende"):
    vistos, pilha = [], list(por_id[i][campo])
    while pilha:
        x = pilha.pop()
        if x not in vistos:
            vistos.append(x)
            pilha.extend(por_id[x][campo])
    return sorted(vistos)


def faltantes(por_id, i):
    """Elos abertos (não fechados) no fecho de dependência de i."""
    return [x for x in fecho(por_id, i) if por_id[x]["estado"] not in FECHA]


def gen_json(ex, decls, elos, por_id, commit):
    contagem = {s: sum(1 for e in elos if e["estado"] == s) for s in ESTADOS}
    idx = {
        "schema": "mcore.final-root.index.v2",
        "fonte_canonica": "atk-kernel/FINAL_ROOT/FINAL_ROOT.lean",
        "gerado_por": "atk-kernel/FINAL_ROOT/gerador/gen_final_root.py",
        "commit_fontes": commit,
        "lean": ex["lean_version"], "toolchain": toolchain(), "mathlib": mathlib_rev(),
        "raiz": {"V2": "ATK.FinalRootSpec.FINAL_ROOT", "CLASSICO": "MCore.Terminal.FINAL_ROOT_SETE_OS",
                 "MATH": "ATK.Coexistence.FINAL_ROOT_MATH", "FDE": "ATK.FDEClosure.CLOSED_FDE"},
        "final_root_classical": ex["final_root_classical"],
        "terminal_certified": False,
        "estados": ESTADOS,
        "contagem_por_estado": contagem,
        "obrigacoes_terminais": [
            dict(o, elo_id=o["nome"], faltam_elos=faltantes(por_id, o["nome"]))
            for o in ex["obrigacoes_terminais"]],
        "elos": elos,
        "por_nome": {n: [e["id"] for e in elos if e["nome"] == n or n in e["suporte"]] for n in decls},
        "instrumentos": ex["instrumentos"],
        "subelos_sem_nome": ex["subelos_sem_nome"],
        "inventario_elos_kernel": inventario_elos(decls),
        "pacotes_por_modulo": (json.loads((PKG / "modulos/INDICE.json").read_text(encoding="utf-8"))["modulos"]
                               if (PKG / "modulos/INDICE.json").exists() else []),
        "avaliacao_por_relacao": {r: [e["id"] for e in elos if e["relacao"] == r] for r in
                                  ["EQUIVALENTE", "MAIS_FORTE_OU_IGUAL", "MAIS_FRACO_OU_IGUAL", "NAO_SUFICIENTE",
                                   "NAO_AVALIADO"]},
        "formatos": {
            "FINAL_ROOT.lean": "fonte canônica (autoridade demonstrativa)",
            "FINAL_ROOT.json": "índice universal bidirecional (id ↔ nome Lean ↔ arquivo:linha ↔ estado)",
            "FINAL_ROOT.tex": "demonstração científica (gerada)", "FINAL_ROOT.pdf": "publicação (gerada do .tex)",
            "FINAL_ROOT.py": "operadores de consulta e verificação do índice",
            "FINAL_ROOT.smt2": "restrições de consistência dos estados (instrumento)",
            "FINAL_ROOT.toml": "parâmetros de execução", "FINAL_ROOT.yaml": "orquestração",
            "FINAL_ROOT.dot": "grafo das cadeias", "FINAL_ROOT.md": "documentação",
            "FINAL_ROOT.olean": "artefato compilado", "FINAL_ROOT.ilean": "informações de elaboração",
            "FINAL_ROOT.build.log": "evidência de compilação e exportação",
            "FINAL_ROOT.axioms.json": "auditoria transitiva de axiomas (Lean.collectAxioms)",
            "FINAL_ROOT.certificate.json": "certificação por evidências",
            "FINAL_ROOT.dependencies.json": "dependências diretas e transitivas",
            "FINAL_ROOT.witnesses.json": "habitantes terminais construídos e wᵢ faltantes",
            "FINAL_ROOT.sha256": "integridade", "FINAL_ROOT.provenance.json": "origem, commits e datas",
            "lakefile.toml": "alvo FINAL_ROOT (atk-kernel/lakefile.toml)",
            "lake-manifest.json": "dependências fixadas (atk-kernel/lake-manifest.json)",
            "lean-toolchain": "versão exata do Lean (atk-kernel/lean-toolchain)"},
        "pacote_23h31": anterior("FINAL_ROOT.json"),
    }
    assert_sem_null(idx)
    dump("FINAL_ROOT.json", idx)
    return idx


def inventario_elos(decls):
    """registro/ELOS_INVENTARIO_*.json (varredura do kernel por ElosSweep.lean): incluído como dado,
    marcando quais teoremas também estão no registro de FINAL_ROOT.lean."""
    fontes = sorted((REPO / "registro").glob("ELOS_INVENTARIO_*.json"))
    if not fontes:
        return {"fonte": "ausente", "elos": []}
    d = json.loads(fontes[-1].read_text(encoding="utf-8"))
    for e in d.get("elos", []):
        e["no_registro_final_root"] = e.get("teorema", "") in decls
    return {"fonte": f"registro/{fontes[-1].name}", "sha256": sha256(fontes[-1]),
            "gerado_por": d.get("gerado_por", ""), "classes": d.get("classes", {}),
            "contagem": d.get("contagem", {}), "elos": d.get("elos", [])}


def gen_dependencies(ex, decls, elos, por_id, commit):
    nomes_reg = set(decls)
    kernel_edges = []
    for n, d in decls.items():
        for u in d["usa"]:
            if u in nomes_reg and u != n:
                kernel_edges.append({"de": n, "para": u, "tipo": "usa_no_kernel"})
    dep = {
        "schema": "mcore.final-root.dependencies.v2",
        "commit_fontes": commit,
        "cadeia": [{"de": e["id"], "para": d, "tipo": "depende"} for e in elos for d in e["depende"]],
        "transitivas": {e["id"]: fecho(por_id, e["id"]) for e in elos},
        "elos_abertos_no_fecho": {e["id"]: faltantes(por_id, e["id"]) for e in elos},
        "kernel_direto": kernel_edges,
        "constantes_usadas": {n: d["usa"] for n, d in decls.items()},
        "auditoria_transitiva": "feita na elaboração de FINAL_ROOT.lean (#final_root_audit)",
        "pacote_23h31": anterior("FINAL_ROOT.dependencies.json"),
    }
    assert_sem_null(dep)
    dump("FINAL_ROOT.dependencies.json", dep)


def gen_witnesses(ex, decls, elos, por_id):
    habit = [{"id": e["id"], "nome": e["nome"], "tipo": decls[e["nome"]]["enunciado"], "estado": e["estado"],
              "certificado_no_kernel": e["certificado_no_kernel"], "url": e["url"]}
             for e in elos if e["papel"] == "habitante"]
    w = [{"id": o["nome"], "construido": False, "estado": o["estado"],
          "enunciado": decls[por_id[o["nome"]]["nome"]]["enunciado"] if o["nome"] in por_id else "",
          "falta": o["falta"], "elos_faltantes": faltantes(por_id, o["nome"]),
          "subelos_abertos_sem_nome": [x for x in ex["subelos_sem_nome"]
                                       if x["familia"].startswith(o["nome"] + ".") and x["estado"] not in FECHA]}
         for o in ex["obrigacoes_terminais"]]
    out = {"schema": "mcore.final-root.witnesses.v2",
           "final_root_classical": ex["final_root_classical"],
           "regra": "Só habitantes construídos no kernel; wᵢ ausentes aparecem com estado e elo faltante.",
           "habitantes_construidos": habit, "testemunhas_terminais": w,
           "pacote_23h31": anterior("FINAL_ROOT.witnesses.json")}
    assert_sem_null(out)
    dump("FINAL_ROOT.witnesses.json", out)


def gen_axioms(ex, decls):
    fora = {n: d["axiomas_fora_do_padrao"] for n, d in decls.items() if d["axiomas_fora_do_padrao"]}
    out = {"schema": "mcore.final-root.axioms.v2",
           "metodo": "Lean.collectAxioms (transitivo) em cada declaração do registro, na elaboração de FINAL_ROOT.lean",
           "padrao": ex["axiomas_padrao"], "proibidos": ["sorryAx"],
           "estado": "VERIFIED" if not fora else "REFUTED",
           "declaracoes_auditadas": len(decls), "fora_do_padrao": fora,
           "por_declaracao": {n: d["axiomas"] for n, d in decls.items()},
           "print_axioms_apelidos": print_axioms_saida(),
           "pacote_23h31": anterior("FINAL_ROOT.axioms.json")}
    assert_sem_null(out)
    dump("FINAL_ROOT.axioms.json", out)


def gen_certificate(ex, decls, elos, commit):
    closed = [e["id"] for e in elos if e["estado"] == "CLOSED_MATH"]
    out = {"schema": "mcore.final-root.certificate.v2",
           "terminal_certified": False,
           "final_root_classical": ex["final_root_classical"],
           "final_root_math": "CLOSED_FDE nas linhas RH e Beal (ATK.FDEClosure.closedFDE_RH_Beal); não decide (closed_fde_nao_decide)",
           "evidencias": {
               "kernel_build": (PKG / "FINAL_ROOT.olean").exists(),
               "build_log": "FINAL_ROOT.build.log",
               "auditoria_axiomas": "FINAL_ROOT.axioms.json",
               "lean": ex["lean_version"], "toolchain": toolchain(), "mathlib": mathlib_rev(),
               "commit_fontes": commit,
               "elos": len(elos), "declaracoes": len(decls),
               "elos_closed_math": closed,
               "elos_por_estado": {s: [e["id"] for e in elos if e["estado"] == s] for s in ESTADOS}},
           "requisitos_para_terminal": ["sete wᵢ : Pᵢ ⊕ ¬Pᵢ construídos no kernel",
                                        "auditoria transitiva só com propext, Classical.choice, Quot.sound",
                                        "fidelidade semântica dos sete enunciados (Hodge: WITNESS_REQUIRED)"],
           "pacote_23h31": anterior("FINAL_ROOT.certificate.json")}
    assert_sem_null(out)
    dump("FINAL_ROOT.certificate.json", out)


COR = {"CLOSED_MATH": "palegreen", "VERIFIED": "lightblue", "REFUTED": "lightpink", "CLOSED_FDE": "khaki",
       "PROOF_REQUIRED": "orange", "OPEN_MATH": "tomato", "WITNESS_REQUIRED": "gold",
       "PARAMETER_UNRESOLVED": "plum", "VERIFICATION_REQUIRED": "lightgray", "CONVERGING": "wheat"}


def gen_dot(ex, decls, elos):
    L = ["// Gerado de FINAL_ROOT.lean por gerador/gen_final_root.py. Arestas sólidas: depende (cadeia);",
         "// tracejadas: constante usada no termo do kernel.", "digraph FINAL_ROOT {", '  rankdir=LR; node [shape=box, style=filled, fontname="DejaVu Sans", fontsize=9];']
    for p in PROBLEMAS:
        L.append(f'  subgraph "cluster_{p}" {{ label="{NOME_PROBLEMA[p]}";')
        for e in elos:
            if e["problema"] == p:
                lab = f'{e["id"]}\\n{e["nome"]}\\n[{e["estado"]}]'
                L.append(f'    "{e["id"]}" [label="{lab}", fillcolor={COR[e["estado"]]}];')
        L.append("  }")
    for e in elos:
        for d in e["depende"]:
            L.append(f'  "{e["id"]}" -> "{d}";')
    nome_id = {}
    for e in elos:
        nome_id.setdefault(e["nome"], e["id"])
    for e in elos:
        for u in decls[e["nome"]]["usa"]:
            if u in nome_id and nome_id[u] != e["id"]:
                L.append(f'  "{e["id"]}" -> "{nome_id[u]}" [style=dashed, color=gray40];')
    for x in ex["instrumentos"]:
        L.append(f'  "{x["id"]}" [shape=note, label="{x["id"]}\\n{x["caminho"]}\\n[{x["estado"]}]", fillcolor={COR[x["estado"]]}];')
        L.append(f'  "{x["id"]}" -> "{x["elo"]}" [style=dotted];')
    L.append("}")
    (PKG / "FINAL_ROOT.dot").write_text("\n".join(L) + "\n", encoding="utf-8")


def gen_md(ex, decls, elos, por_id, commit):
    L = ["# FINAL_ROOT", "",
         "Pacote gerado de `FINAL_ROOT.lean` (fonte canônica) por `gerador/gen_final_root.py`. "
         "O Lean é a autoridade; `FINAL_ROOT.json` é o índice universal; os demais formatos derivam dele.", "",
         f"- Commit das fontes: `{commit}`", f"- Lean: {ex['lean_version']} ({toolchain()}), Mathlib `{mathlib_rev()}`",
         f"- **FINAL_ROOT_CLASSICAL: {ex['final_root_classical']}** (`MCore.Terminal.nenhuma_fechada`)",
         "- FINAL_ROOT_MATH: habitante `CLOSED_FDE` nas linhas RH e Beal (`ATK.FDEClosure.closedFDE_RH_Beal`), "
         "que não decide os enunciados (`ATK.FDEClosure.closed_fde_nao_decide`).",
         f"- Registro: {len(elos)} elos, {len(decls)} declarações auditadas na elaboração, "
         "0 axioma fora de `propext`, `Classical.choice`, `Quot.sound`.", "",
         "## Estado das sete obrigações terminais", "",
         "| wᵢ | estado | elos abertos no fecho | subelos abertos sem nome Lean | falta (registro do kernel) |", "|---|---|---|---|---|"]
    for o in ex["obrigacoes_terminais"]:
        fal = ", ".join(faltantes(por_id, o["nome"])) or "—"
        nsub = sum(1 for x in ex["subelos_sem_nome"] if x["familia"].startswith(o["nome"] + ".") and x["estado"] not in FECHA)
        L.append(f"| {o['nome']} | {o['estado']} | {fal} | {nsub} | {'; '.join(o['falta'])} |")
    L += ["", "## O que falta (curto, para colar em outra ferramenta)", ""]
    for e in elos:
        if e["papel"] == "elo_aberto" or (e["papel"] == "terminal" and e["estado"] not in FECHA):
            dd = decls[e['nome']]
            txt = dd['enunciado'] + ((" := " + dd['definicao']) if dd.get('definicao') else "")
            L.append(f"- **{e['id']}** `{e['nome']}` [{e['estado']}]: `{' '.join(txt.split())[:400]}`")
    L += ["", "Uma proposta externa (por exemplo, colada de outro assistente) entra neste pacote só depois de "
          "compilada no kernel ou conferida contra o código, com a origem registrada em `FINAL_ROOT.provenance.json`.", ""]
    for p in PROBLEMAS:
        L += [f"## {NOME_PROBLEMA[p]}", "", "| id | papel | declaração | estado | relação com Pᵢ | depende |",
              "|---|---|---|---|---|---|"]
        for e in elos:
            if e["problema"] == p:
                L.append(f"| {e['id']} | {e['papel']} | [`{e['nome']}`]({e['url']}) | {e['estado']} | {e['relacao']} | {', '.join(e['depende']) or '—'} |")
        subs = [x for x in ex["subelos_sem_nome"] if x["familia"].startswith(f"w_{p}.")]
        if subs:
            L += ["", "Subelos sem declaração Lean própria:", "", "| família | subelo | estado | nota |", "|---|---|---|---|"]
            for x in subs:
                L.append(f"| {x['familia']} | {x['subelo']} | {x['estado']} | {x['nota']} |")
        L.append("")
    L += ["## Instrumentos (não fecham nada)", "", "| id | caminho | estado | elo | nota |", "|---|---|---|---|---|"]
    for x in ex["instrumentos"]:
        L.append(f"| {x['id']} | `{x['caminho']}` | {x['estado']} | {x['elo']} | {x['nota']} |")
    inv = inventario_elos(decls)
    if inv["elos"]:
        L += ["", f"## Inventário de elos do kernel ({inv['fonte']})", "",
              f"Varredura automática ({inv['gerado_por']}): todo teorema do ATK cuja conclusão ou hipótese é um Pᵢ.", "",
              "| alvo | classe | quantidade |", "|---|---|---|"]
        for alvo, cs in sorted(inv["contagem"].items()):
            for c, n in sorted(cs.items()):
                L.append(f"| {alvo} | {c} | {n} |")
        L += ["", "Classes: " + "; ".join(f"{k}: {v}" for k, v in inv["classes"].items()), ""]
    ind = PKG / "modulos/INDICE.json"
    if ind.exists():
        L += ["", "## Pacotes por módulo (modulos/)", "", "| módulo | pasta | estado | declarações |", "|---|---|---|---|"]
        for m in json.loads(ind.read_text(encoding="utf-8"))["modulos"]:
            L.append(f"| {m['modulo']} | `{m['pasta']}/` (.lean, .json, .log, .tex, .pdf) | {m['estado']} | {m['declaracoes']} |"
                     + (f" {m['motivo']}" if m.get("motivo") else ""))
    L += ["", "## Reprodução", "", "```", "cd atk-kernel", "lake build FINAL_ROOT",
          "python3 FINAL_ROOT/gerador/gen_final_root.py all", "python3 FINAL_ROOT/FINAL_ROOT.py verificar", "```", ""]
    (PKG / "FINAL_ROOT.md").write_text("\n".join(L), encoding="utf-8")


def tex_esc(s):
    rep = {"\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "$": r"\$", "&": r"\&", "#": r"\#",
           "^": r"\^{}", "_": r"\_", "%": r"\%", "~": r"\~{}"}
    return "".join(rep.get(c, c) for c in s)


def gen_tex(ex, decls, elos, por_id, commit):
    T = [r"""\documentclass[11pt,a4paper]{article}
\usepackage{fontspec}
\setmainfont{DejaVu Serif}\setsansfont{DejaVu Sans}\setmonofont[Scale=0.85]{DejaVu Sans Mono}
\usepackage{polyglossia}\setdefaultlanguage{brazil}
\usepackage[a4paper,margin=2.2cm]{geometry}
\usepackage{fvextra,longtable,booktabs,xcolor,graphicx}
\usepackage[hidelinks]{hyperref}
\setlength{\emergencystretch}{4em}\sloppy
\fvset{breaklines,breakanywhere,fontsize=\small,frame=leftline}
\title{FINAL\_ROOT\\\large demonstração integral, cadeias e certificação}
\author{Tiago Fagliari}""",
         r"\date{Gerado de \texttt{atk-kernel/FINAL\_ROOT/FINAL\_ROOT.lean} --- commit \texttt{" + commit[:12] + "}}",
         r"\begin{document}\maketitle",
         r"\begin{abstract}",
         tex_esc(f"Este documento é gerado da fonte canônica FINAL_ROOT.lean (Lean {ex['lean_version']}, Mathlib {mathlib_rev()[:12]}). "
                 f"Cada elo traz o nome Lean, o arquivo e a linha, o enunciado impresso pelo próprio Lean e os axiomas transitivos. "
                 f"Estado clássico: FINAL_ROOT_CLASSICAL = {ex['final_root_classical']}. Nenhum wᵢ terminal está construído; "
                 f"a camada FDE tem habitante nas linhas RH e Beal e não decide os enunciados. "
                 f"{len(elos)} elos, {len(decls)} declarações auditadas, nenhum axioma fora de propext, Classical.choice e Quot.sound."),
         r"\end{abstract}", r"\tableofcontents",
         r"\section{Definição terminal}",
         tex_esc("FINAL_ROOT(S) := { I : UniversalIndex S // VERIFIED_INDEX I } (espelho de MCore.GlobalVerification). "
                 "O fechamento é Nonempty(FINAL_ROOT S). Com a especificação Clay, o tipo é habitado exatamente quando os metadados "
                 "e os oito produtores valem (G.exato); com a especificação fiel, exatamente quando as lacunas reais valem (G.exato_real). "
                 "FINAL_ROOT_CLASSICAL é o produto de Pᵢ ⊕ ¬Pᵢ sobre os sete enunciados; FINAL_ROOT_MATH é o produto de D⁺ᵢ ⊕ D⁻ᵢ."),
         r"\section{Obrigações terminais}",
         r"\begin{longtable}{p{1.8cm}p{4.4cm}p{8.6cm}}\toprule $w_i$ & estado & falta \\ \midrule"]
    for o in ex["obrigacoes_terminais"]:
        T.append(tex_esc(o["nome"]) + " & " + tex_esc(o["estado"]) + " & " + tex_esc("; ".join(o["falta"])) + r" \\")
    T.append(r"\bottomrule\end{longtable}")
    for p in PROBLEMAS:
        T.append(r"\section{" + tex_esc(NOME_PROBLEMA[p]) + "}")
        for e in elos:
            if e["problema"] != p:
                continue
            d = decls[e["nome"]]
            T.append(r"\subsection*{" + tex_esc(f"{e['id']} — {e['papel']} — {e['estado']}") + "}")
            T.append(r"\noindent\texttt{" + tex_esc(e["nome"]) + r"}\\ \href{" + e["url"] + r"}{\texttt{" +
                     tex_esc(f"{d['arquivo']}:{d['linha']}") + r"}}\\")
            if e["nota"]:
                T.append(tex_esc(e["nota"]) + r"\\")
            if d["doc"]:
                T.append(r"\textit{" + tex_esc(" ".join(d["doc"].split())) + r"}\\")
            T.append(r"\begin{Verbatim}")
            T.append((d["enunciado"] + ((" :=\n" + d["definicao"]) if d.get("definicao") else "")).replace(r"\end{Verbatim}", r"\end {Verbatim}"))
            T.append(r"\end{Verbatim}")
            info = [f"natureza: {d['natureza']}", f"axiomas: {', '.join(d['axiomas']) or 'nenhum'}",
                    (f"certificado no kernel: {'sim' if e['certificado_no_kernel'] else 'não'}" if e["estado"] in FECHA
                     else f"estado aberto; suporte provado no kernel: {'sim' if e['suporte_provado_no_kernel'] else 'não'}")]
            if e["relacao"] != "NAO_APLICAVEL":
                info.append(f"relação com Pᵢ: {e['relacao']}" + (f" ({', '.join(e['relacao_certificado'])})" if e["relacao_certificado"] else ""))
            if e["depende"]:
                info.append("depende: " + ", ".join(e["depende"]))
            if e["dependentes"]:
                info.append("usado por: " + ", ".join(e["dependentes"]))
            for s_ in e["suporte"]:
                ds = decls[s_]
                info.append(f"suporte: {s_} ({ds['arquivo']}:{ds['linha']}; {ds['natureza']})")
            T.append(r"\begin{itemize}\setlength\itemsep{0pt}" + "".join(r"\item " + tex_esc(x) for x in info) + r"\end{itemize}")
        subs = [x for x in ex["subelos_sem_nome"] if x["familia"].startswith(f"w_{p}.")]
        if subs:
            T.append(r"\subsection*{Subelos sem declaração Lean própria}\begin{itemize}" + "".join(
                r"\item " + tex_esc(f"{x['familia']}: {x['subelo']} [{x['estado']}] {x['nota']}") for x in subs) + r"\end{itemize}")
    T.append(r"\section{Instrumentos}" + tex_esc("Instrumentos numéricos ou externos ao kernel: nunca fecham um elo."))
    T.append(r"\begin{itemize}" + "".join(r"\item " + tex_esc(f"{x['id']} ({x['caminho']}) [{x['estado']}] → {x['elo']}: {x['nota']}")
                                         for x in ex["instrumentos"]) + r"\end{itemize}")
    if (GER / "grafo.pdf").exists():
        T.append(r"\section{Grafo das cadeias}\noindent\includegraphics[width=\textwidth,height=0.85\textheight,keepaspectratio]{gerador/grafo.pdf}")
    T.append(r"\section{Reprodução}\begin{Verbatim}" + "\ncd atk-kernel\nlake build FINAL_ROOT\npython3 FINAL_ROOT/gerador/gen_final_root.py all\n" + r"\end{Verbatim}")
    T.append(r"\end{document}")
    (PKG / "FINAL_ROOT.tex").write_text("\n".join(T) + "\n", encoding="utf-8")


def gen_toml(ex, commit):
    txt = f'''# FINAL_ROOT — parâmetros de execução (gerado; editar o gerador, não este arquivo)
[fonte]
canonica = "atk-kernel/FINAL_ROOT/FINAL_ROOT.lean"
indice = "atk-kernel/FINAL_ROOT/FINAL_ROOT.json"
commit = "{commit}"

[lean]
toolchain = "{toolchain()}"
versao = "{ex['lean_version']}"
mathlib = "{mathlib_rev()}"
alvo = "FINAL_ROOT"
lakefile = "atk-kernel/lakefile.toml"

[auditoria]
axiomas_padrao = {json.dumps(ex["axiomas_padrao"], ensure_ascii=False)}
proibidos = ["sorryAx"]
estados = {json.dumps(ESTADOS)}
estados_que_exigem_certificado = {json.dumps(sorted(FECHA))}

[estado]
final_root_classical = "{ex['final_root_classical']}"
terminal_certified = false

[exportacao]
variavel = "FINAL_ROOT_EXPORT"
saida = "atk-kernel/FINAL_ROOT/gerador/lean-export.json"
'''
    (PKG / "FINAL_ROOT.toml").write_text(txt, encoding="utf-8")


def gen_yaml():
    txt = '''# FINAL_ROOT — orquestração (gerado). Ordem: build → export → gen → pdf → sha → verificar.
# Nenhuma etapa dispara deploy; nada aqui publica fora do repositório.
pipeline:
  nome: final-root
  diretorio: atk-kernel
  etapas:
    - id: build
      comando: lake build FINAL_ROOT
      produz: [FINAL_ROOT/FINAL_ROOT.olean, FINAL_ROOT/FINAL_ROOT.ilean, FINAL_ROOT/FINAL_ROOT.build.log]
      observacao: não recompila se .lake/build já tem o .olean atual
    - id: export
      comando: python3 FINAL_ROOT/gerador/gen_final_root.py export
      requer: [build]
      produz: [FINAL_ROOT/gerador/lean-export.json]
    - id: gen
      comando: python3 FINAL_ROOT/gerador/gen_final_root.py gen
      requer: [export]
      produz: [FINAL_ROOT.json, FINAL_ROOT.dependencies.json, FINAL_ROOT.witnesses.json, FINAL_ROOT.axioms.json,
               FINAL_ROOT.certificate.json, FINAL_ROOT.dot, FINAL_ROOT.md, FINAL_ROOT.tex, FINAL_ROOT.toml,
               FINAL_ROOT.yaml, FINAL_ROOT.smt2, FINAL_ROOT.provenance.json]
    - id: smt
      comando: python3 FINAL_ROOT/FINAL_ROOT.py smt
      requer: [gen]
      observacao: instrumento (z3); não fecha nada
    - id: pdf
      comando: python3 FINAL_ROOT/gerador/gen_final_root.py pdf
      requer: [gen]
      produz: [FINAL_ROOT.pdf]
    - id: sha
      comando: python3 FINAL_ROOT/gerador/gen_final_root.py sha
      requer: [pdf]
      produz: [FINAL_ROOT.sha256]
    - id: verificar
      comando: python3 FINAL_ROOT/FINAL_ROOT.py verificar
      requer: [sha]
regras:
  autoridade: FINAL_ROOT.lean
  indice: FINAL_ROOT.json
  null: proibido
  closed_math: somente com certificado do kernel
  auxiliares: não substituem habitantes nem bloqueiam provas
'''
    (PKG / "FINAL_ROOT.yaml").write_text(txt, encoding="utf-8")


def smt_sym(s):
    return "|" + s.replace("|", "/") + "|"


def gen_smt2(ex, elos, commit):
    L = [f"; FINAL_ROOT.smt2 — gerado de FINAL_ROOT.lean (commit {commit[:12]}). INSTRUMENTO: não fecha nada.",
         "; Codifica os estados do registro e as regras do pacote; (check-sat) deve dar sat.",
         "; O bloco final (push/pop) pede as sete wᵢ em CLOSED_MATH com os fatos do kernel: deve dar unsat.",
         "(set-logic ALL)", "(set-option :produce-models true)",
         "(declare-datatypes ((Estado 0)) ((" + " ".join(f"({s})" for s in ESTADOS) + ")))",
         "(declare-fun estado (String) Estado)", "(declare-fun certificado (String) Bool)",
         "(define-fun fecha ((e Estado)) Bool (or (= e VERIFIED) (= e CLOSED_MATH) (= e REFUTED) (= e CLOSED_FDE)))"]
    for e in elos:
        i = e["id"]
        L.append(f'(assert (= (estado "{i}") {e["estado"]}))')
        L.append(f'(assert (= (certificado "{i}") {"true" if e["certificado_no_kernel"] else "false"}))')
    L.append("; regra: estado que fecha exige certificado do kernel")
    for e in elos:
        L.append(f'(assert (=> (fecha (estado "{e["id"]}")) (certificado "{e["id"]}")))')
    L.append("; regra: um elo terminal só fecha se todos os elos de que depende fecham")
    for e in elos:
        if e["depende"]:
            conj = " ".join(f'(fecha (estado "{d}"))' for d in e["depende"])
            L.append(f'(assert (=> (= (estado "{e["id"]}") CLOSED_MATH) (and {conj})))')
    L += ["(check-sat)", "(push 1)", "; refutação: FINAL_ROOT_CLASSICAL = 7/7 é incompatível com o registro"]
    ws = [o["nome"] for o in ex["obrigacoes_terminais"]]
    L.append("(declare-fun estado2 (String) Estado)")
    for e in elos:
        if e["id"] not in ws:
            L.append(f'(assert (= (estado2 "{e["id"]}") {e["estado"]}))')
    for w in ws:
        L.append(f'(assert (= (estado2 "{w}") CLOSED_MATH))')
        L.append(f'(assert (=> (fecha (estado2 "{w}")) (certificado "{w}")))')
    for e in elos:
        if e["id"] in ws and e["depende"]:
            conj = " ".join(f'(fecha (estado2 "{d}"))' for d in e["depende"])
            L.append(f'(assert (=> (= (estado2 "{e["id"]}") CLOSED_MATH) (and {conj})))')
    L += ["(check-sat)", "(pop 1)", "; restrições numéricas existentes (instrumentos), com sha256:"]
    smtdir = REPO / "formatos/smtlib"
    for f in sorted(smtdir.glob("*.smt2")):
        L.append(f"; formatos/smtlib/{f.name} sha256={sha256(f)}")
    (PKG / "FINAL_ROOT.smt2").write_text("\n".join(L) + "\n", encoding="utf-8")


def gen_provenance(ex, commit):
    autores = git(f"log -1 --format=%an {COMMIT_PACOTE_ANTERIOR}") or "desconhecido"
    out = {"schema": "mcore.final-root.provenance.v2",
           "repositorio": "ShantiDraconis/M-Core",
           "commit_fontes": commit,
           "data_geracao_utc": datetime.datetime.now(datetime.timezone.utc).replace(tzinfo=None).replace(microsecond=0).isoformat() + "Z",
           "lean": ex["lean_version"], "toolchain": toolchain(), "mathlib": mathlib_rev(),
           "fonte_canonica": "atk-kernel/FINAL_ROOT/FINAL_ROOT.lean",
           "gerador": "atk-kernel/FINAL_ROOT/gerador/gen_final_root.py",
           "pacote_anterior": {"commit": COMMIT_PACOTE_ANTERIOR, "autor": autores,
                               "arquivos": PRE_EXISTENTES,
                               "tratamento": "conteúdo preservado sob a chave pacote_23h31 em cada arquivo"},
           "livro": {"caminho": "papers/04-livro", "pdf": "papers/pdf/04-livro.pdf",
                     "relacao": "texto científico extenso; FINAL_ROOT.tex é o documento gerado do registro"},
           "propostas_externas": (json.loads((GER / "propostas_externas.json").read_text(encoding="utf-8"))
                                  if (GER / "propostas_externas.json").exists() else []),
           "politica_propostas_externas": "proposta colada pelo titular (por exemplo, de outro assistente) entra só depois de compilada ou conferida contra o código; registrar aqui origem, data e commit de verificação",
           "pacote_23h31": anterior("FINAL_ROOT.provenance.json")}
    assert_sem_null(out)
    dump("FINAL_ROOT.provenance.json", out)


def cmd_gen():
    ex, decls, elos, por_id, commit = carregar()
    gen_dot(ex, decls, elos)
    if shutil.which("dot"):
        sh(f"dot -Tpdf {PKG/'FINAL_ROOT.dot'} -o {GER/'grafo.pdf'}", check=False)
    gen_json(ex, decls, elos, por_id, commit)
    gen_dependencies(ex, decls, elos, por_id, commit)
    gen_witnesses(ex, decls, elos, por_id)
    gen_axioms(ex, decls)
    gen_certificate(ex, decls, elos, commit)
    gen_md(ex, decls, elos, por_id, commit)
    gen_tex(ex, decls, elos, por_id, commit)
    gen_toml(ex, commit)
    gen_yaml()
    gen_smt2(ex, elos, commit)
    gen_provenance(ex, commit)
    print(f"gen ok: {len(elos)} elos, {len(decls)} declarações")


def cmd_pdf():
    for _ in range(2):
        r = sh("xelatex -interaction=nonstopmode -halt-on-error FINAL_ROOT.tex", cwd=PKG, check=False)
    if r.returncode != 0:
        sys.stderr.write(r.stdout[-4000:])
        raise SystemExit("xelatex falhou")
    for ext in ("aux", "log", "out", "toc"):
        p = PKG / f"FINAL_ROOT.{ext}"
        if p.exists():
            p.unlink()
    print("pdf ok")


def cmd_sha():
    linhas = []
    for p in sorted(PKG.rglob("*")):
        if p.is_file() and p.name != "FINAL_ROOT.sha256":
            linhas.append(f"{sha256(p)}  {p.relative_to(PKG)}")
    for extra in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        linhas.append(f"{sha256(KERNEL/extra)}  ../{extra}")
    (PKG / "FINAL_ROOT.sha256").write_text("\n".join(linhas) + "\n", encoding="utf-8")
    print("sha ok:", len(linhas), "arquivos")


# ---------------------------------------------------------------- subelos → bloco gerado em FINAL_ROOT.lean

NOME_RE = re.compile(r"\bATK\.[A-Za-z0-9_.']+")


def lean_str(x):
    return json.dumps(x, ensure_ascii=False)


def modulo_de(nome):
    partes = nome.split(".")
    for k in range(len(partes) - 1, 1, -1):
        mod = ".".join(partes[:k])
        if (KERNEL / (mod.replace(".", "/") + ".lean")).exists():
            return mod
    return ""


def cmd_subelos():
    fontes = sorted((REPO / "registro").glob("SUBELOS_*.json"))
    if not fontes:
        print("sem registro/SUBELOS_*.json")
        return
    src = fontes[-1]
    d = json.loads(src.read_text(encoding="utf-8"))
    elos, sem, mods = [], [], set()

    def nome_ok(n):
        m = modulo_de(n)
        if m:
            mods.add(m)
        return bool(m)

    for w, fams in d.items():
        if not w.startswith("w_"):
            continue
        for k, f in enumerate(fams, 1):
            fid = f"{w}.F{k}"
            dec = f.get("decomposicao", "")
            nomes = [n for n in NOME_RE.findall(dec) if nome_ok(n)]
            rel = "EQUIVALENTE" if ("↔" in dec or (nomes and "_iff" in nomes[0])) else ("MAIS_FORTE_OU_IGUAL" if "suficiente" in dec else "NAO_AVALIADO")
            sup = [n for n in NOME_RE.findall(f.get("monotona", "")) if nome_ok(n)]
            if nomes:
                elos.append(
                    "  { id := %s, problema := %s, papel := .%s, nome := ``%s, estado := VERIFIED,\n"
                    "    suporte := [%s], relacao := %s, relacaoCert := [``%s],\n    nota := %s }"
                    % (lean_str(fid), lean_str(w[2:]), "equivalencia" if rel == "EQUIVALENTE" else "reducao",
                       nomes[0], ", ".join("``" + x for x in nomes[1:] + sup), lean_str(rel), nomes[0],
                       lean_str(f"família {f['familia']} de {w} ({src.name})")))
            else:
                sem.append("  ⟨%s, %s, OPEN_MATH, %s⟩" % (lean_str(fid), lean_str(f["familia"]), lean_str(dec)))
            for j, sub in enumerate(f.get("subelos", []), 1):
                est_raw = sub.get("estado", "OPEN_MATH")
                est = next((x for x in ESTADOS if est_raw.startswith(x)), "OPEN_MATH")
                if est_raw != est:
                    sub = dict(sub, nota=(est_raw[len(est):].strip(" ()") + ("; " + sub["nota"] if sub.get("nota") else "")))
                ts = [n for n in NOME_RE.findall(sub.get("teorema", "")) if nome_ok(n)]
                nota = sub["subelo"] + ((" — " + sub["nota"]) if sub.get("nota") else "")
                if ts:
                    elos.append(
                        "  { id := %s, problema := %s, papel := .prova, nome := ``%s, estado := %s,\n"
                        "    suporte := [%s], depende := [%s], nota := %s }"
                        % (lean_str(f"{fid}.{j}"), lean_str(w[2:]), ts[0], est,
                           ", ".join("``" + x for x in ts[1:]),
                           lean_str(fid) if nomes else "", lean_str(nota)))
                else:
                    nota_s = sub.get("nota", "")
                    if est in ("VERIFIED", "CLOSED_MATH", "REFUTED", "CLOSED_FDE"):
                        nota_s = f"registrado como {est} em {src.name} sem teorema do kernel; " + nota_s
                        est = "VERIFICATION_REQUIRED"
                    sem.append("  ⟨%s, %s, %s, %s⟩" % (lean_str(fid), lean_str(sub["subelo"]), est,
                                                       lean_str(nota_s)))
    bloco = ("-- BEGIN SUBELOS (gerado de registro/SUBELOS_*.json por gerador/gen_final_root.py subelos)\n"
             f"-- fonte: registro/{src.name} (sha256 {sha256(src)})\n"
             "def cadeiasSubelos : List Elo := [\n" + ",\n".join(elos) + "\n]\n\n"
             "def subelosSemNome : List SubeloSemNome := [\n" + ",\n".join(sem) + "\n]\n-- END SUBELOS")
    imps = ("-- BEGIN IMPORTS SUBELOS (gerado de registro/SUBELOS_*.json por gerador/gen_final_root.py subelos)\n"
            + "".join(f"import {m}\n" for m in sorted(mods)) + "-- END IMPORTS SUBELOS")
    lean = (PKG / "FINAL_ROOT.lean").read_text(encoding="utf-8")
    lean = re.sub(r"-- BEGIN SUBELOS.*?-- END SUBELOS", lambda _: bloco, lean, flags=re.S)
    lean = re.sub(r"-- BEGIN IMPORTS SUBELOS.*?-- END IMPORTS SUBELOS", lambda _: imps, lean, flags=re.S)
    (PKG / "FINAL_ROOT.lean").write_text(lean, encoding="utf-8")
    print(f"subelos: {len(elos)} elos com nome Lean, {len(sem)} sem nome; módulos {sorted(mods)}")


# ---------------------------------------------------------------- pacotes por módulo

def lean_ident(n):
    return ".".join("«" + c + "»" for c in n.split("."))


def build_lines(mod):
    out = []
    for lg in sorted(Path("/home/claude").glob("build*.log")) + [PKG / "FINAL_ROOT.build.log"]:
        if lg.exists():
            for l in lg.read_text(encoding="utf-8", errors="replace").splitlines():
                if re.search(r"\b" + re.escape(mod) + r"\b", l) and ("Built" in l or "error" in l or "Replayed" in l):
                    out.append(f"[{lg.name}] {l}")
    return out


def tex_modulo(short, dados, commit, nota=""):
    T = [r"""\documentclass[11pt,a4paper]{article}
\usepackage{fontspec}
\setmainfont{DejaVu Serif}\setsansfont{DejaVu Sans}\setmonofont[Scale=0.85]{DejaVu Sans Mono}
\usepackage{polyglossia}\setdefaultlanguage{brazil}
\usepackage[a4paper,margin=2.2cm]{geometry}
\usepackage{fvextra,xcolor}
\usepackage[hidelinks]{hyperref}
\setlength{\emergencystretch}{4em}
\fvset{breaklines,breakanywhere,fontsize=\small,frame=leftline}""",
         r"\title{" + tex_esc(dados["modulo"]) + r"}\author{Tiago Fagliari}",
         r"\date{Pacote do FINAL\_ROOT --- fonte \texttt{" + tex_esc(dados["arquivo"]) + r"} --- commit \texttt{" + commit[:12] + "}}",
         r"\begin{document}\maketitle"]
    T.append(tex_esc(f"Estado do pacote: {dados['estado_pacote']}. {nota}") + r"\par")
    T.append(tex_esc(f"Declarações: {len(dados['declaracoes'])}; com axioma fora de propext, Classical.choice e Quot.sound: {dados.get('com_axioma_fora_do_padrao', 0)}.") + r"\par")
    for d in dados["declaracoes"]:
        T.append(r"\subsection*{" + tex_esc(d["nome"]) + "}")
        T.append(r"\noindent " + tex_esc(f"{d.get('tipo_declaracao', '')} · {d.get('natureza', '')} · linha {d.get('linha', 0)}") + r"\\")
        if d.get("doc"):
            T.append(r"\textit{" + tex_esc(" ".join(d["doc"].split())) + r"}\\")
        if d.get("enunciado"):
            T.append(r"\begin{Verbatim}")
            T.append((d["enunciado"] + ((" :=\n" + d["definicao"]) if d.get("definicao") else "")).replace(r"\end{Verbatim}", r"\end {Verbatim}"))
            T.append(r"\end{Verbatim}")
        if "axiomas" in d:
            T.append(tex_esc("axiomas: " + (", ".join(d["axiomas"]) or "nenhum")) + r"\par")
    T.append(r"\end{document}")
    return "\n".join(T) + "\n"


def xelatex(dirp, base):
    for _ in range(2):
        r = sh(f"xelatex -interaction=nonstopmode -halt-on-error {base}.tex", cwd=dirp, check=False)
    for ext in ("aux", "log", "out", "toc"):
        q = dirp / f"{base}.{ext}"
        if q.exists():
            q.unlink()
    if r.returncode != 0:
        raise SystemExit(f"xelatex falhou em {dirp}/{base}.tex")


def cmd_modulos():
    commit = base_commit()
    MODDIR.mkdir(exist_ok=True)
    resumo = []
    for js in sorted(MODEXP.glob("*.json")):
        dados = json.loads(js.read_text(encoding="utf-8"))
        mod = dados["modulo"]
        short = mod.split(".")[-1]
        src = KERNEL / (mod.replace(".", "/") + ".lean")
        dst = MODDIR / short
        dst.mkdir(exist_ok=True)
        shutil.copy2(src, dst / f"{short}.lean")
        dados.update({"arquivo": f"atk-kernel/{mod.replace('.', '/')}.lean", "commit_fontes": commit,
                      "sha256_fonte": sha256(src), "url": f"{REPO_URL}/blob/{commit}/atk-kernel/{mod.replace('.', '/')}.lean",
                      "estado_pacote": "VERIFIED" if dados["com_axioma_fora_do_padrao"] == 0 else "VERIFICATION_REQUIRED",
                      "copia": f"{short}.lean é cópia byte a byte da fonte (sha256 igual); a fonte compilada é o arquivo do atk-kernel"})
        for d in dados["declaracoes"]:
            d["url"] = f"{REPO_URL}/blob/{commit}/atk-kernel/{mod.replace('.', '/')}.lean#L{d['linha']}"
        assert_sem_null(dados)
        (dst / f"{short}.json").write_text(json.dumps(dados, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        # log: build + #print axioms literal
        ax = GER / f"axiomas_{short}.lean"
        ax.write_text(f"import {mod}\n" + "".join(f"#print axioms {lean_ident(d['nome'])}\n" for d in dados["declaracoes"]
                                                  if d.get("natureza") != "construcao" or d.get("tipo_declaracao") in ("def", "theorem")),
                      encoding="utf-8")
        r = sh(f"lake env lean {ax}", check=False)
        log = [f"# {mod} — pacote FINAL_ROOT", f"# commit das fontes: {commit}", f"# fonte: {dados['arquivo']} sha256 {dados['sha256_fonte']}",
               f"# toolchain: {toolchain()} · mathlib {mathlib_rev()}", "", "## build (lake)"] + (build_lines(mod) or ["(módulo já compilado; reaproveitado do build anterior)"]) + \
              ["", f"## #print axioms (lake env lean {ax.relative_to(KERNEL)}; rc {r.returncode})", r.stdout.strip(), r.stderr.strip()]
        ax.unlink()
        (dst / f"{short}.tex").write_text(tex_modulo(short, dados, commit), encoding="utf-8")
        xelatex(dst, short)  # apaga o .log do LaTeX; o .log do pacote é escrito depois
        (dst / f"{short}.log").write_text("\n".join(log) + "\n", encoding="utf-8")
        resumo.append({"modulo": mod, "pasta": f"modulos/{short}", "estado": dados["estado_pacote"],
                       "declaracoes": len(dados["declaracoes"]), "print_axioms_rc": r.returncode})
    for short, (rel, motivo) in NAO_COMPILADOS.items():
        src = REPO / rel
        dst = MODDIR / short
        dst.mkdir(exist_ok=True)
        shutil.copy2(src, dst / f"{short}.lean")
        txt = src.read_text(encoding="utf-8", errors="replace")
        decls = []
        for i, l in enumerate(txt.splitlines(), 1):
            m = re.match(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:({\[]+)", l)
            if m:
                decls.append({"nome": m.group(2), "tipo_declaracao": m.group(1), "linha": i,
                              "url": f"{REPO_URL}/blob/{commit}/{rel}#L{i}"})
        dados = {"schema": "mcore.final-root.modulo.v1", "modulo": short, "arquivo": rel, "commit_fontes": commit,
                 "sha256_fonte": sha256(src), "estado_pacote": "VERIFICATION_REQUIRED", "motivo": motivo,
                 "metodo": "varredura do texto-fonte (sem kernel): nomes e linhas, sem enunciado elaborado nem axiomas",
                 "declaracoes": decls}
        (dst / f"{short}.json").write_text(json.dumps(dados, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        (dst / f"{short}.tex").write_text(tex_modulo(short, dados, commit, motivo), encoding="utf-8")
        xelatex(dst, short)
        (dst / f"{short}.log").write_text(f"# {short} — não compilado neste pacote\n# motivo: {motivo}\n# fonte: {rel} sha256 {dados['sha256_fonte']}\n", encoding="utf-8")
        resumo.append({"modulo": short, "pasta": f"modulos/{short}", "estado": "VERIFICATION_REQUIRED",
                       "declaracoes": len(decls), "motivo": motivo})
    (MODDIR / "INDICE.json").write_text(json.dumps({"schema": "mcore.final-root.modulos.v1", "commit_fontes": commit,
                                                     "modulos": resumo}, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print("modulos ok:", len(resumo))


def main():
    c = sys.argv[1] if len(sys.argv) > 1 else "all"
    if c == "build":
        cmd_build()
    elif c == "export":
        cmd_export()
    elif c == "gen":
        cmd_gen()
    elif c == "modulos":
        cmd_modulos()
    elif c == "subelos":
        cmd_subelos()
    elif c == "pdf":
        cmd_pdf()
    elif c == "sha":
        cmd_sha()
    elif c == "all":
        if not (KERNEL / ".lake/build/lib/lean/FINAL_ROOT.olean").exists():
            cmd_build()
        cmd_export()
        cmd_modulos()
        cmd_gen()
        cmd_pdf()
        cmd_sha()
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
