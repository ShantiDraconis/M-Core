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
  python3 FINAL_ROOT/gerador/gen_final_root.py descargas # registro/DESCARGAS_CONDICIONAIS_*.json → classe de cada PASS_CONDICIONAL na auditoria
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

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "mcnf"))
import vetor_estrutural  # noqa: E402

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
           "VERIFICATION_REQUIRED", "REFUTED", "VERIFIED", "CLOSED_MATH", "CONVERGING", "CLOSED_FDE",
           "VERIFIED_EXTERNAL"]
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
    # Lei de Integridade Vetorial: cada lacuna mantém a projeção escalar e ganha o vetor ao lado.
    obj = vetor_estrutural.vetorizar(vetor_estrutural.remover_vetores(obj), f"atk-kernel/FINAL_ROOT/{nome}")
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
        if d["modulo"] == "FINAL_ROOT":
            d["commit_origem"], d["pr_origem"], d["data_origem"] = "pacote FINAL_ROOT", "#287 e seguintes", ""
        else:
            o = git_origem(d["arquivo"], d["linha"])
            d["commit_origem"], d["pr_origem"], d["data_origem"] = o["commit"], o["pr"], o["data"]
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
        e["commit_origem"], e["pr_origem"], e["data_origem"] = d["commit_origem"], d["pr_origem"], d["data_origem"]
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


def visoes(elos, decls):
    """Classificação densa do registro: habitantes, não habitantes, leis, teoremas conectivos, elos abertos."""
    def item(e):
        d = decls[e["nome"]]
        return {"id": e["id"], "nome": e["nome"], "estado": e["estado"], "enunciado": d["enunciado"],
                "definicao": d.get("definicao", ""), "arquivo": d["arquivo"], "linha": d["linha"],
                "commit_origem": d["commit_origem"], "pr_origem": d["pr_origem"], "axiomas": d["axiomas"]}
    hab = [item(e) for e in elos if e["estado"] in ("VERIFIED", "CLOSED_MATH", "CLOSED_FDE")
           and decls[e["nome"]]["natureza"] in ("prova", "construcao") and e["papel"] not in ("definicao",)]
    inab = []
    for e in elos:
        if e["estado"] == "REFUTED":
            refs = [x for x in [e["nome"]] + e["suporte"] if decls[x]["natureza"] == "prova"]
            inab.append(dict(item(e), refutado_por=refs))
    leis = [item(e) for e in elos if e["papel"] == "equivalencia" and e["estado"] in FECHA]
    conect = [item(e) for e in elos if e["problema"] == "GLOBAL" and e["papel"] in ("equivalencia", "reducao", "prova")]
    abertos = [dict(item(e), relacao=e["relacao"]) for e in elos if e["estado"] not in FECHA]
    return {"habitantes": hab, "nao_habitantes": inab, "leis": leis, "teoremas_conectivos": conect,
            "elos_abertos": abertos}


CALCULOS = ["numerics/gram_schur_arb.json", "numerics/lambda_N_moebius_corrigido_cert.json",
            "registro/certificados_arb/zeta_ABC_20261222.json", "atk-kernel/numerics/xi_janelas_ordem4_6.json",
            "registro/GRAM_SCHUR_20261223.json"]


def calculos():
    out = []
    for rel in CALCULOS:
        p = REPO / rel
        if not p.exists():
            continue
        try:
            d = json.loads(p.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            continue
        txt = json.dumps(d, ensure_ascii=False)
        resumo = d if len(txt) < 12000 else {k: v for k, v in d.items() if len(json.dumps(v, ensure_ascii=False)) < 3000}
        o = git_origem(rel, 1)
        out.append({"arquivo": rel, "sha256": sha256(p), "commit_origem": o["commit"], "pr_origem": o["pr"],
                    "estado": "VERIFICATION_REQUIRED (cálculo fora do kernel)", "conteudo": resumo,
                    "truncado": len(txt) >= 12000})
    return out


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
        "visoes": visoes(elos, decls),
        "calculos_explicitos": calculos(),
        "auditoria_passa_falha": (json.loads((PKG / "FINAL_ROOT.auditoria.json").read_text(encoding="utf-8"))["contagem"]
                                  if (PKG / "FINAL_ROOT.auditoria.json").exists() else {}),
        "descargas_condicionais": (json.loads((PKG / "FINAL_ROOT.auditoria.json").read_text(encoding="utf-8"))
                                   .get("descargas", {}).get("contagem", {})
                                   if (PKG / "FINAL_ROOT.auditoria.json").exists() else {}),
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
       "PARAMETER_UNRESOLVED": "plum", "VERIFICATION_REQUIRED": "lightgray", "CONVERGING": "wheat",
       "VERIFIED_EXTERNAL": "lightcyan"}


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
        L += [f"## {NOME_PROBLEMA[p]}", "", "| id | papel | declaração | estado | relação com Pᵢ | depende | origem |",
              "|---|---|---|---|---|---|---|"]
        for e in elos:
            if e["problema"] == p:
                L.append(f"| {e['id']} | {e['papel']} | [`{e['nome']}`]({e['url']}) | {e['estado']} | {e['relacao']} | {', '.join(e['depende']) or '—'} | {e['pr_origem']} `{e['commit_origem'][:8]}` |")
        subs = [x for x in ex["subelos_sem_nome"] if x["familia"].startswith(f"w_{p}.")]
        if subs:
            L += ["", "Subelos sem declaração Lean própria:", "", "| família | subelo | estado | nota |", "|---|---|---|---|"]
            for x in subs:
                L.append(f"| {x['familia']} | {x['subelo']} | {x['estado']} | {x['nota']} |")
        L.append("")
    vis = visoes(elos, decls)
    for titulo, chave in [("Habitantes construídos no kernel", "habitantes"), ("Não habitantes (refutações)", "nao_habitantes"),
                          ("Leis (equivalências certificadas)", "leis"), ("Teoremas conectivos", "teoremas_conectivos")]:
        L += [f"## {titulo} ({len(vis[chave])})", ""]
        for x in vis[chave]:
            extra = (" — refutado por " + ", ".join(f"`{r}`" for r in x["refutado_por"])) if x.get("refutado_por") else ""
            L.append(f"- **{x['id']}** `{x['nome']}` [{x['estado']}] {x['arquivo']}:{x['linha']} · {x['pr_origem']}{extra}")
        L.append("")
    aud = PKG / "FINAL_ROOT.auditoria.json"
    if aud.exists():
        L += md_auditoria(json.loads(aud.read_text(encoding="utf-8")))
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


TIPO = {"⨅": "iInf ", "𝔤": "g", "𝒬": "Q"}  # glifos sem fonte disponível (DejaVu); nota no documento


def tipo(s):
    return "".join(TIPO.get(c, c) for c in s)


def tex_esc(s):
    rep = {"\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "$": r"\$", "&": r"\&", "#": r"\#",
           "^": r"\^{}", "_": r"\_", "%": r"\%", "~": r"\~{}"}
    return "".join(rep.get(c, c) for c in tipo(s))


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
                T.append(r"{\small " + tex_esc(" ".join(d["doc"].split())) + r"}\\")
            T.append(r"\begin{Verbatim}")
            T.append(tipo(d["enunciado"] + ((" :=\n" + d["definicao"]) if d.get("definicao") else "")).replace(r"\end{Verbatim}", r"\end {Verbatim}"))
            T.append(r"\end{Verbatim}")
            info = [f"natureza: {d['natureza']}", f"axiomas: {', '.join(d['axiomas']) or 'nenhum'}",
                    (f"certificado no kernel: {'sim' if e['certificado_no_kernel'] else 'não'}" if e["estado"] in FECHA
                     else f"estado aberto; suporte provado no kernel: {'sim' if e['suporte_provado_no_kernel'] else 'não'}")]
            info.append(f"origem: {d['pr_origem']} commit {d['commit_origem'][:12]} {d['data_origem']}")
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
    # só arquivos versionados: .olean, __pycache__ e modulos-export não existem num clone limpo
    versionados = subprocess.run(["git", "ls-files", "-z", "."], cwd=PKG, capture_output=True, text=True,
                                 check=True).stdout.split("\0")
    for p in sorted(PKG / f for f in versionados if f):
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
            T.append(r"{\small " + tex_esc(" ".join(d["doc"].split())) + r"}\\")
        if d.get("enunciado"):
            T.append(r"\begin{Verbatim}")
            T.append(tipo(d["enunciado"] + ((" :=\n" + d["definicao"]) if d.get("definicao") else "")).replace(r"\end{Verbatim}", r"\end {Verbatim}"))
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


# ---------------------------------------------------------------- auditoria passa/falha do inventário de elos

AUDIT_LEAN = r"""
open Lean Elab Command Meta

def padraoAx : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#auditar_elos" : command => do
  let some src := (← IO.getEnv "ELOS_IN") | throwError "falta ELOS_IN"
  let some dst := (← IO.getEnv "ELOS_OUT") | throwError "falta ELOS_OUT"
  let nomes := ((← IO.FS.readFile src).splitOn "\n").filter (· ≠ "")
  let env ← getEnv
  let mut out : Array Json := #[]
  for s in nomes do
    let n := s.toName
    match env.find? n with
    | none => out := out.push (Json.mkObj [("teorema", toJson s), ("existe", toJson false)])
    | some ci =>
      let axs ← liftCoreM (collectAxioms n)
      let fora := axs.filter fun a => !(padraoAx.contains a)
      let tipo ← liftTermElabM (do return toString (← ppExpr ci.type))
      let hips ← liftTermElabM <| forallTelescopeReducing ci.type fun xs _ => do
        let mut hs : Array String := #[]
        for x in xs do
          let t ← inferType x
          if (← isProp t) then
            unless (← x.fvarId!.getBinderInfo).isInstImplicit do
              hs := hs.push (toString (← ppExpr t))
        return hs
      let linha : Nat := match (← findDeclarationRanges? n) with
        | some r => r.range.pos.line
        | none => 0
      out := out.push (Json.mkObj [("teorema", toJson s), ("existe", toJson true),
        ("enunciado", toJson tipo), ("axiomas", toJson (axs.map toString).toList),
        ("axiomas_fora_do_padrao", toJson (fora.map toString).toList),
        ("hipoteses_prop", toJson hips.toList), ("linha", toJson linha)])
  IO.FS.writeFile dst ((Json.arr out).pretty ++ "\n")
  logInfo m!"auditados {out.size}"

#auditar_elos
"""


def git_origem(arquivo, linha, cache={}):
    """Commit que escreveu a linha da declaração (git blame) e o PR em que entrou no main."""
    chave = (arquivo, linha)
    if chave in cache:
        return cache[chave]
    res = {"commit": "", "pr": "", "data": ""}
    if linha:
        b = sh(f"git blame -L {linha},{linha} --porcelain -- {arquivo}", cwd=REPO, check=False).stdout.splitlines()
        if b:
            c = b[0].split()[0]
            res["commit"] = c
            for l in b:
                if l.startswith("committer-time "):
                    res["data"] = datetime.datetime.fromtimestamp(int(l.split()[1]), datetime.timezone.utc).strftime("%Y-%m-%d")
            m = sh(f"git log --merges --ancestry-path --format=%s {c}..HEAD", cwd=REPO, check=False).stdout.splitlines()
            for subj in reversed(m):
                mm = re.search(r"#(\d+)", subj)
                if mm:
                    res["pr"] = "#" + mm.group(1)
                    break
            if not res["pr"]:
                mm = re.search(r"#(\d+)", git(f"log -1 --format=%s {c}"))
                res["pr"] = ("#" + mm.group(1)) if mm else "commit direto no main"
    cache[chave] = res
    return res


def estado_no_registro(nome):
    """Se a hipótese é o nome de um elo do registro, devolve id e estado (ex.: RH_Edrei já CLOSED_MATH)."""
    if EXPORT.exists():
        for e in json.loads(EXPORT.read_text(encoding="utf-8"))["elos"]:
            if e["nome"] == nome:
                return {"elo_registro": e["id"], "estado_registro": e["estado"]}
    return {"elo_registro": "fora do registro", "estado_registro": "OPEN_MATH (não classificada no registro)"}


def situacao_classes(teorema):
    p = PKG / "FINAL_ROOT.classes.json"
    if not p.exists():
        return "não classificada"
    for e in json.loads(p.read_text(encoding="utf-8"))["elos"]:
        if e["teorema"] == teorema:
            return e["situacao"]
    return "não classificada"


def classe_da_hipotese(h):
    """Classe e estado vindos de FINAL_ROOT.classes.json (gerado pelo próprio Lean), se existir."""
    p = PKG / "FINAL_ROOT.classes.json"
    if not p.exists():
        return {"classe": "não classificada", "estado_classe": "OPEN_MATH", "reducao": "—"}
    cl = json.loads(p.read_text(encoding="utf-8"))
    achados = [v for k, v in cl["hipoteses"].items() if v.get("cabeca") == h or k == h]
    if not achados:
        return {"classe": "PARAMETRO (premissa dependente de variável ligada)", "estado_classe": "NAO_APLICAVEL",
                "reducao": "não é lacuna"}
    v = achados[0]
    return {"classe": str(v["classe"]), "estado_classe": v["estado"], "reducao": v["reducao"]}


def cmd_auditoria_classes():
    """Acrescenta à auditoria existente a classe de cada hipótese e a situação de cada elo condicional
    (de FINAL_ROOT.classes.json), sem refazer a auditoria (preserva origem por git blame)."""
    p = PKG / "FINAL_ROOT.auditoria.json"
    aud = json.loads(p.read_text(encoding="utf-8"))
    for h, v in aud["hipoteses_que_faltam"].items():
        v.update(classe_da_hipotese(h))
    for e in aud["elos"]:
        e["situacao_classes"] = situacao_classes(e["teorema"]) if e["veredito"] == "PASS_CONDICIONAL" else "—"
    cl = json.loads((PKG / "FINAL_ROOT.classes.json").read_text(encoding="utf-8"))
    aud["classes"] = {"fonte": "FINAL_ROOT.classes.json", "contagem": cl["contagem"]}
    if "classe e situação" not in aud["metodo"]:
        aud["metodo"] += "; classe e situação de cada hipótese de FINAL_ROOT.classes.json (scripts/ClassesHipoteses.lean)"
    assert_sem_null(aud)
    dump("FINAL_ROOT.auditoria.json", aud)
    print("auditoria-classes ok:", cl["contagem"])


def cmd_auditoria():
    fontes = sorted((REPO / "registro").glob("ELOS_INVENTARIO_*.json"))
    inv = json.loads(fontes[-1].read_text(encoding="utf-8"))
    mods = sorted({e["modulo"] for e in inv["elos"]})
    nomes = sorted({e["teorema"] for e in inv["elos"]})
    entrada, saida = GER / "auditoria_nomes.txt", GER / "auditoria_saida.json"
    entrada.write_text("\n".join(nomes) + "\n", encoding="utf-8")
    script = GER / "auditoria_elos.lean"
    script.write_text("import Lean\n" + "".join(f"import {m}\n" for m in mods) + AUDIT_LEAN, encoding="utf-8")
    env = dict(os.environ, ELOS_IN=str(entrada), ELOS_OUT=str(saida))
    r = sh(f"lake env lean {script}", env=env, check=False)
    if r.returncode != 0:
        sys.stderr.write(r.stdout[-3000:] + r.stderr[-3000:])
        raise SystemExit("auditoria falhou")
    res = {x["teorema"]: x for x in json.loads(saida.read_text(encoding="utf-8"))}
    commit = base_commit()
    elos = []
    for e in inv["elos"]:
        a = res[e["teorema"]]
        if not a["existe"]:
            veredito, motivo = "FAIL", "declaração ausente no build atual"
        elif a["axiomas_fora_do_padrao"]:
            veredito, motivo = "FAIL", "axioma fora do padrão: " + ", ".join(a["axiomas_fora_do_padrao"])
        elif e["incondicional"]:
            veredito, motivo = "PASS_INCONDICIONAL", "kernel aceita sem hipótese aberta"
        else:
            veredito, motivo = "PASS_CONDICIONAL", "kernel aceita; fecha só com as hipóteses listadas"
        arq = "atk-kernel/" + e["modulo"].replace(".", "/") + ".lean"
        org = git_origem(arq, a.get("linha", 0)) if a["existe"] else {"commit": "", "pr": "", "data": ""}
        situ = situacao_classes(e["teorema"]) if veredito == "PASS_CONDICIONAL" else "—"
        elos.append(dict(e, veredito=veredito, motivo=motivo, situacao_classes=situ, enunciado=a.get("enunciado", ""),
                         axiomas=a.get("axiomas", []), hipoteses_prop=a.get("hipoteses_prop", []),
                         parametro_que_falta=e["hipoteses"], arquivo=arq, linha=a.get("linha", 0),
                         url=f"{REPO_URL}/blob/{commit}/{arq}#L{a.get('linha', 0)}",
                         commit_origem=org["commit"], pr_origem=org["pr"], data_origem=org["data"]))
    cont = {}
    for e in elos:
        cont.setdefault(e["alvo"], {}).setdefault(e["veredito"], 0)
        cont[e["alvo"]][e["veredito"]] += 1
    REAIS = ("ATK.", "MCore.")
    ABERTOS_MATHLIB = {"RiemannHypothesis", "FermatLastTheorem"}
    hip, cond = {}, {}
    for e in elos:
        if e["veredito"] == "PASS_CONDICIONAL":
            for h in e["hipoteses"]:
                alvo_ = hip if (h.startswith(REAIS) or h in ABERTOS_MATHLIB) else cond
                alvo_.setdefault(h, []).append(e["teorema"])
    out = {"schema": "mcore.final-root.auditoria.v1", "fonte": f"registro/{fontes[-1].name}",
           "sha256_fonte": sha256(fontes[-1]), "commit_fontes": commit, "lean": toolchain(), "mathlib": mathlib_rev(),
           "metodo": "lake env lean sobre o build atual: existência, Lean.collectAxioms transitivo, hipóteses Prop do enunciado; classe e situação de cada hipótese de FINAL_ROOT.classes.json (scripts/ClassesHipoteses.lean)",
           "criterio": {"PASS_INCONDICIONAL": "existe, só axiomas padrão, sem hipótese aberta (fecha o elo no kernel)",
                        "PASS_CONDICIONAL": "existe, só axiomas padrão, depende das hipóteses listadas (parâmetro que falta)",
                        "FAIL": "ausente no build ou com axioma fora do padrão"},
           "contagem": cont,
           "hipoteses_que_faltam": {h: dict({"usada_por": sorted(v), "quantidade": len(v)}, **estado_no_registro(h),
                                            **classe_da_hipotese(h))
                                    for h, v in sorted(hip.items(), key=lambda kv: -len(kv[1]))},
           "condicoes_de_parametro": {h: len(v) for h, v in sorted(cond.items(), key=lambda kv: -len(kv[1]))},
           "nota": "hipoteses_que_faltam: enunciados do ATK/MCore (ou RiemannHypothesis, FermatLastTheorem) que um elo condicional recebe como hipótese; condicoes_de_parametro: cabeças de hipóteses genéricas (desigualdades, igualdades, pertinência) que fazem parte do enunciado e não são lacunas",
           "elos": elos}
    assert_sem_null(out)
    dump("FINAL_ROOT.auditoria.json", out)
    for f in (entrada, saida, script):
        f.unlink()
    print("auditoria ok:", cont)


CLASSES_DESCARGA = {
    "DESCARREGADO": "toda hipótese aberta do enunciado é teorema do kernel; a versão incondicional está nomeada",
    "DESCARGA_PARCIAL": "parte das hipóteses é teorema do kernel; as restantes ficam listadas (abertas)",
    "SO_DOMINIO": "só condições de domínio sobre as variáveis do próprio enunciado (ε > 0, s ∈ S…): incondicional no domínio",
    "CONSEQUENCIA_DO_ALVO": "a hipótese é o próprio alvo Pᵢ (elo do tipo Pᵢ → X)",
    "CRITERIO_DE_REFUTACAO": "a hipótese é do lado de refutação (X → ¬Pᵢ); fica nomeada, não se descarrega",
    "HIPOTESE_ABERTA": "depende de hipótese nomeada ainda aberta no kernel",
}
ABERTAS_DESCARGA = {"ABERTA", "ABERTA_PARAMETRICA", "ABERTA_NO_KERNEL", "FECHADA_SEM_NOME"}


def _topo(s, alvos):
    """Posições de `alvos` fora de parênteses, colchetes, chaves e ⟨⟩."""
    d, pos = 0, []
    for i, ch in enumerate(s):
        if ch in "([{⟨":
            d += 1
        elif ch in ")]}⟩":
            d -= 1
        elif d == 0 and ch in alvos:
            pos.append(i)
    return pos


def _sem_parenteses(p):
    p = p.strip()
    while p.startswith("(") and p.endswith(")") and all(x >= 0 for x in _profundidades(p[1:-1])):
        p = p[1:-1].strip()
    return p


def _profundidades(s):
    d, out = 0, []
    for ch in s:
        if ch in "([{⟨":
            d += 1
        elif ch in ")]}⟩":
            d -= 1
        out.append(d)
    return out


IDENT = re.compile(r"(?<![\w.'₀-₉])([^\W\d][\w'₀-₉ᵢ]*)")


def premissas_do_enunciado(enunciado):
    """Premissas de topo de um enunciado elaborado (texto do ppExpr): `∀ binders,` e `A →`; um `↔` de topo
    encerra (a seta liga mais forte que `↔`). Devolve (premissas, variáveis ligadas)."""
    s = " ".join(enunciado.split())
    ligadas, prem = set(), []
    while True:
        s = s.strip()
        if s.startswith("∀"):
            virg = _topo(s, ",")
            if not virg:
                break
            b, s = s[1:virg[0]], s[virg[0] + 1:]
            m = re.match(r"\s*([^\W\d][\w'₀-₉ᵢ]*)\s*(∈|>|<|≥|≤|≠)\s*(.+)$", b)
            if m and not b.strip().startswith(("(", "{", "[")):
                ligadas.add(m.group(1))
                prem.append(f"{m.group(1)} {m.group(2)} {m.group(3).strip()}")
                continue
            for grupo in re.findall(r"[\(\{\[⦃]([^:]*?):", b) or [b]:
                ligadas.update(IDENT.findall(grupo))
            if not re.search(r"[\(\{\[⦃]", b):
                ligadas.update(IDENT.findall(b))
            continue
        # um binder de topo (∀, ∃, fun) vai até o fim; um ↔ de topo antes dele é o conectivo principal
        ligs = _topo(s, "∀∃λ") + \
            [m.start() for m in re.finditer(r"\bfun\b", s) if _profundidades(s[:m.start() + 1])[-1] == 0]
        corte = min(ligs) if ligs else len(s)
        setas = [i for i in _topo(s, "→") if i < corte]
        if any(i < corte for i in _topo(s, "↔")) or not setas:
            break
        prem.append(_sem_parenteses(s[:setas[0]]))
        s = s[setas[0] + 1:]
    return prem, ligadas


def classe_premissa(p, ligadas, cur):
    sem = cur["hipoteses_sem_nome"]
    m = re.match(r"[¬(\s]*([^\s()]+)", p)
    cabeca = m.group(1) if m else ""
    if p in cur["provas_de_hipoteses"]:
        x = cur["provas_de_hipoteses"][p]
        return {"texto": p, "classe": "PROVADA", "nome": p, "prova": x["prova"], "evidencia": x["evidencia"]}
    if p in sem:
        x = sem[p]
        d = {"texto": p, "classe": x["estado"], "nome": x["nome"]}
        if x["estado"] == "PROVADA":
            d.update(prova=x["prova"], evidencia=x["evidencia"])
        if "fonte" in x:
            d["fonte"] = x["fonte"]
        return d
    if p in cur["alvos"]:
        return {"texto": p, "classe": "ALVO", "nome": p}
    usa = set(IDENT.findall(p)) & ligadas
    if cabeca in cur["hipoteses_nomeadas_abertas"]:
        return {"texto": p, "classe": "ABERTA_PARAMETRICA" if usa else "ABERTA", "nome": cabeca,
                "nota": cur["hipoteses_nomeadas_abertas"][cabeca]}
    if usa:
        return {"texto": p, "classe": "DOMINIO", "nome": "condição do enunciado", "cabeca": cabeca}
    return {"texto": p, "classe": "FECHADA_SEM_NOME", "nome": ""}


def classe_elo(ps, override):
    if override:
        return override
    k = {x["classe"] for x in ps}
    if k & ABERTAS_DESCARGA:
        return "DESCARGA_PARCIAL" if "PROVADA" in k else "HIPOTESE_ABERTA"
    if "LADO_DE_REFUTACAO" in k:
        return "CRITERIO_DE_REFUTACAO"
    if "PROVADA" in k:
        return "DESCARREGADO"
    if "ALVO" in k:
        return "CONSEQUENCIA_DO_ALVO"
    return "SO_DOMINIO"


def cmd_descargas():
    fontes = sorted((REPO / "registro").glob("DESCARGAS_CONDICIONAIS_*.json"))
    if not fontes:
        raise SystemExit("falta registro/DESCARGAS_CONDICIONAIS_*.json")
    cur = json.loads(fontes[-1].read_text(encoding="utf-8"))
    aud_p = PKG / "FINAL_ROOT.auditoria.json"
    a = json.loads(aud_p.read_text(encoding="utf-8"))
    cont, sem_nome = {}, []
    for e in a["elos"]:
        e.pop("descarga", None)
        if e["veredito"] != "PASS_CONDICIONAL":
            continue
        ps_txt, lig = premissas_do_enunciado(e["enunciado"])
        ps = [classe_premissa(p, lig, cur) for p in ps_txt]
        c = classe_elo(ps, cur["classe_por_elo"].get(e["teorema"], ""))
        d = {"classe": c, "premissas": ps,
             "restantes": [x["nome"] or x["texto"] for x in ps if x["classe"] in ABERTAS_DESCARGA]}
        v = cur["versoes_incondicionais"].get(e["teorema"])
        if v:
            d["versao"] = v["versao"]
            d["estado_versao"] = v["estado"]
            for k in ("equivalente_compilado", "nota"):
                if k in v:
                    d[k] = v[k]
        elif c in ("DESCARREGADO", "DESCARGA_PARCIAL"):
            raise SystemExit(f"{e['teorema']}: {c} sem versão nomeada em {fontes[-1].name}")
        sem_nome += [(e["teorema"], x["texto"]) for x in ps if x["classe"] == "FECHADA_SEM_NOME"]
        e["descarga"] = d
        cont.setdefault(e["alvo"], {}).setdefault(c, 0)
        cont[e["alvo"]][c] += 1
    como_premissa = {}
    for e in a["elos"]:
        for x in e.get("descarga", {}).get("premissas", []):
            como_premissa.setdefault(x.get("cabeca") or x["nome"], set()).add(x["classe"])
    for h, v in a["hipoteses_que_faltam"].items():
        x = cur["provas_de_hipoteses"].get(h)
        if x:
            v["estado_kernel"] = f"PROVADA: {x['prova']}"
        elif h in cur["hipoteses_nomeadas_abertas"]:
            v["estado_kernel"] = cur["hipoteses_nomeadas_abertas"][h]
        elif como_premissa.get(h):
            v["estado_kernel"] = "PARAMETRICA: predicado sobre variável do próprio enunciado (condição de domínio, não lacuna)"
        else:
            v["estado_kernel"] = "NAO_E_PREMISSA_DE_TOPO: só aparece ao desdobrar a definição do alvo ou da conclusão"
    total = {}
    for cs in cont.values():
        for c, n in cs.items():
            total[c] = total.get(c, 0) + n
    a["descargas"] = {"fonte": f"registro/{fontes[-1].name}", "sha256_fonte": sha256(fontes[-1]),
                      "modulo_lean": cur["modulo_lean"], "criterio": CLASSES_DESCARGA,
                      "contagem": cont, "total": total,
                      "versoes_pendentes": sorted({e["descarga"]["versao"] for e in a["elos"]
                                                   if e.get("descarga", {}).get("estado_versao") == "VERIFICATION_REQUIRED"}),
                      "fechadas_sem_nome": [f"{t}: {p}" for t, p in sem_nome]}
    assert_sem_null(a)
    dump("FINAL_ROOT.auditoria.json", a)
    # derivados que dependem só da auditoria: o campo do índice e a seção do .md
    ji = PKG / "FINAL_ROOT.json"
    if ji.exists():
        j = json.loads(ji.read_text(encoding="utf-8"))
        novo = {}
        for k, v in j.items():
            if k == "descargas_condicionais":
                continue
            novo[k] = v
            if k == "auditoria_passa_falha":
                novo["descargas_condicionais"] = cont
        dump("FINAL_ROOT.json", novo)
    mi = PKG / "FINAL_ROOT.md"
    if mi.exists():
        txt = mi.read_text(encoding="utf-8")
        ini = txt.find("## Auditoria passa/falha do inventário")
        fim = txt.find("\n## ", ini + 1)
        if ini >= 0 and fim > 0:
            mi.write_text(txt[:ini] + "\n".join(md_auditoria(a)) + txt[fim:], encoding="utf-8")
    print("descargas ok:", total, "| fechadas sem nome:", len(sem_nome))


def md_auditoria(a_):
    L = [f"## Auditoria passa/falha do inventário ({a_['fonte']})", "",
         "| alvo | PASS incondicional | PASS condicional | FAIL |", "|---|---|---|---|"]
    for alvo, c in sorted(a_["contagem"].items()):
        L.append(f"| {alvo} | {c.get('PASS_INCONDICIONAL', 0)} | {c.get('PASS_CONDICIONAL', 0)} | {c.get('FAIL', 0)} |")
    L += ["", "Hipóteses que faltam (parâmetro exato) e quantos teoremas dependem de cada uma:", ""]
    for h, v in a_["hipoteses_que_faltam"].items():
        est = f" — {v['estado_kernel']}" if v.get("estado_kernel") else ""
        L.append(f"- `{h}`: {v['quantidade']}{est}")
    L.append("")
    d = a_.get("descargas")
    if d:
        cs = list(CLASSES_DESCARGA)
        L += [f"### Descarga dos PASS condicionais ({d['fonte']})", "",
              "| alvo | " + " | ".join(cs) + " |", "|---|" + "---|" * len(cs)]
        for alvo, c in sorted(d["contagem"].items()):
            L.append(f"| {alvo} | " + " | ".join(str(c.get(k, 0)) for k in cs) + " |")
        L.append("| total | " + " | ".join(str(d["total"].get(k, 0)) for k in cs) + " |")
        L += [""] + [f"- **{k}**: {v}" for k, v in CLASSES_DESCARGA.items()] + [""]
        L += ["| elo condicional | classe | versão sem a hipótese | estado | hipóteses restantes |", "|---|---|---|---|---|"]
        for e in a_["elos"]:
            x = e.get("descarga")
            if x and (x["classe"] in ("DESCARREGADO", "DESCARGA_PARCIAL") or x.get("versao")):
                L.append(f"| `{e['teorema']}` | {x['classe']} | `{x.get('versao', '')}` | {x.get('estado_versao', '')} | "
                         + (", ".join(f"`{r}`" for r in x["restantes"]) or "—") + " |")
        L += ["", f"Módulo Lean: `{d['modulo_lean']['arquivo']}` ({d['modulo_lean']['estado']}).", ""]
    return L



# ---------------------------------------------------------------- classes das hipóteses dos elos condicionais

# Premissa fechada que é o próprio enunciado de uma obrigação: o elo é a implicação a partir dela
# (direção), não uma hipótese que falta.
OBRIGACOES_DIRECAO = {"RiemannHypothesis", "Not", "ATK.Conditional.Beal.BealConjecture",
                      "ATK.LigacaoBSD.ClayBSD", "ATK.LigacaoPNP.PneNP"}

# Classe de cada hipótese fechada, pela constante de cabeça. Classe 1 é decidida pelo próprio Lean
# (teorema com o mesmo enunciado e só axiomas padrão); esta tabela só cobre as classes 2 e 3.
CLASSE_MANUAL = {
    "ATK.LigacaoBSD.Modularidade": (2, "PROOF_REQUIRED", "Wiles; Taylor–Wiles; Breuil–Conrad–Diamond–Taylor (2001): modularidade dá a continuação inteira de L(E,s)", "raiz: implica ATK.FC.HasseWeil.HasseWeilQ (ATK.IntegracaoFCBSDMW.hasseWeilQ_de_modularidade)"),
    "ATK.FC.HasseWeil.HasseWeilQ": (2, "PROOF_REQUIRED", "consequência da modularidade (BCDT 2001)", "reduzida a ATK.LigacaoBSD.Modularidade (ATK.IntegracaoFCBSDMW.hasseWeilQ_de_modularidade)"),
    "ATK.FC.HasseWeil.HasMeromorphicContinuation": (2, "PROOF_REQUIRED", "consequência da modularidade (BCDT 2001)", "segue de HasseWeilQ (HasAnalyticContinuation.hasMeromorphicContinuation)"),
    "ATK.LigacaoBSD.Continuacao": (2, "PROOF_REQUIRED", "consequência da modularidade (BCDT 2001)", "caso de uma curva de ATK.LigacaoBSD.Modularidade"),
    "ATK.LigacaoBSD.MordellWeil": (2, "PROOF_REQUIRED", "Mordell (1922), Weil (1929)", "reduzida a MordellWeilFraco (ATK.BSDInvariantes.mordellWeil_of_fraco: descida + altura da Mathlib)"),
    "ATK.FC.BSD.MordellWeilQ": (2, "PROOF_REQUIRED", "Mordell (1922), Weil (1929)", "reduzida a MordellWeilFraco (ATK.IntegracaoFCBSDMW.mordellWeilQ)"),
    "ATK.BSDInvariantes.MordellWeilFraco": (2, "PROOF_REQUIRED", "Mordell–Weil fraco (Silverman, AEC VIII.1, X.1)", "provada no kernel: ATK.MordellWeilGeral.mordellWeilFraco (classe 1 quando o build a contém)"),
    "ATK.Conditional.BSD.GrossZagierKolyvagin": (2, "PROOF_REQUIRED", "Gross–Zagier (1986), Kolyvagin (1990): posto analítico ≤ 1", "—"),
    "FermatLastTheorem": (2, "VERIFIED_EXTERNAL", "Wiles (1995), Taylor–Wiles (1995); formalização completa da Anthropic (anthropics/fermats-last-theorem 6e837e7, Mathlib v4.33.0) ligada em atk-fermat, nunca compilada neste repositório (registro/EXECUCOES_EXTERNAS_20261223.json)", "provado no kernel para 3 ≤ n ≤ 22 e todo primo regular (ATK.FermatRegular); para 23, 29, 31 falta só o critério de Kummer (ATK.KummerBernoulli); 37 é irregular (irregular_37); ponte única com Mordell–Weil: curva de Frey (ATK.PonteFreyMW.equacao_frey_mw)"),
    "ATK.BealDarmonMerel.DarmonMerel": (2, "PROOF_REQUIRED", "Darmon–Merel (1997), Poonen (1998)", "—"),
    "ATK.FechamentoO1.RiemannVonMangoldt": (2, "PROOF_REQUIRED", "von Mangoldt (1905)", "—"),
    "ATK.FechamentoO1.HadamardXi": (2, "PROOF_REQUIRED", "Hadamard (1893)", "—"),
    "ATK.FechamentoO1.LittlewoodSobRH": (2, "PROOF_REQUIRED", "Littlewood (1912); Titchmarsh §14.2", "—"),
    "ATK.FechamentoO1.NecessidadeRH": (2, "PROOF_REQUIRED", "Báez-Duarte (2003), Burnol (2002): RH ⇒ d_N → 0", "estrutura de quatro peças publicadas (rvm, hadamard, littlewood, dedução)"),
    "ATK.ZeroClasses.PontesRH.PonteDeBruijnNewman": (2, "PROOF_REQUIRED", "de Bruijn (1950), Newman (1976)", "—"),
    "ATK.ZeroClasses.PontesRH.PonteRodgersTao": (2, "PROOF_REQUIRED", "Rodgers–Tao (2020): Λ ≥ 0", "—"),
    "ATK.ZeroClasses.Lagarias.RecLagarias": (2, "PROOF_REQUIRED", "Lagarias (2007), via o produto de Hadamard de ξ", "—"),
    "ATK.ZeroClasses.Lagarias.RecMonotonia": (2, "PROOF_REQUIRED", "Sondow–Dumitrescu (2010)", "—"),
    "ATK.DBN.S": (2, "PROOF_REQUIRED", "de Bruijn (1950), Newman (1976): o conjunto dos t com H_t de zeros reais é não vazio, limitado inferiormente, fechado e para cima", "—"),
    "Iff": (2, "PROOF_REQUIRED", "critério publicado tomado como hipótese (ex.: Báez-Duarte 2003) ou equivalência testada", "ver enunciado"),
    "ATK.QuasiRiemann.QuasiRH": (2, "PROOF_REQUIRED", "OpenAI (2026), openai/math 1581d4c: provada em Lean e certificada no CI do M-Core (atk-kernel/externo, execução 38735388197) na Mathlib d13f23b; prova externa, texto sem revisão por pares", "não importável no build do kernel (Mathlib 56a0058) sem porte; ver registro/EXECUCOES_EXTERNAS_20261223.json; versão interna incondicional: θ = 1 (ATK.QuasiRiemann.zeroLivre_um)"),
    "ATK.QuasiRiemann.ZeroLivreAcima": (3, "OPEN_MATH", "região sem zeros Re s > θ: θ ≥ 7/8 pela prova externa da OpenAI; θ < 7/8 aberto", "versão interna incondicional: θ = 1 (ATK.QuasiRiemann.zeroLivre_um)"),
    "ATK.ZeroClasses.BDTheta.PisoPonderado": (3, "OPEN_MATH", "questão aberta Q2(iii)", "—"),
    "ATK.Conditional.BSD.RankOpen": (3, "OPEN_MATH", "BSD para posto analítico ≥ 2 (parte da obrigação O7)", "—"),
    "ATK.Conditional.BSD.RefinedOpen": (3, "OPEN_MATH", "fórmula refinada de BSD (parte da obrigação O7)", "—"),
    "ATK.ConcreteTerminalCertificate.ConcreteFive": (3, "OPEN_MATH", "conjunção de cinco obrigações", "—"),
    "ATK.ZeroClasses.Forcar.Hext": (3, "OPEN_MATH", "testemunha de refutação (zeros fora da reta em alturas ilimitadas): implica ¬RH", "não removível por prova salvo se RH for falsa"),
    "ATK.ErrosAnaliticos.Mplus": (3, "OPEN_MATH", "contrafactual: a premissa é uma equivalência candidata; o teorema mostra que ela implicaria ¬RH (critério de refutação da afirmação, não lacuna)", "—"),
    "0 ≤ ATK.DBN.Lambda": (2, "PROOF_REQUIRED", "Rodgers–Tao (2020): Λ ≥ 0", "mesmo conteúdo de ATK.ZeroClasses.PontesRH.PonteRodgersTao"),
    "ATK.ZeroClasses.Zeta.ForaCritico": (3, "OPEN_MATH", "testemunha de refutação (zero fora da reta crítica): implica ¬RH", "não removível por prova salvo se RH for falsa"),
    "⨅ N, ATK.Conditional.Riemann.DN N ≠ 0": (3, "OPEN_MATH", "lado de refutação: ínfimo de D_N positivo equivale a ¬RH", "não removível por prova salvo se RH for falsa"),
    "ATK.NecessidadeBD.EntradasNecessidade": (2, "PROOF_REQUIRED", "Báez-Duarte (2003): entradas da necessidade", "—"),
}


def classe_de(premissa, cab):
    if cab in OBRIGACOES_DIRECAO:
        return {"classe": "DIRECAO", "estado": "NAO_APLICAVEL",
                "justificativa": "premissa é o enunciado da obrigação (ou sua negação): o elo é a implicação a partir dela",
                "reducao": "—"}
    genericas = {"Iff", "ATK.DBN.S"}
    for rodada in (False, True):
        for chave, (c, est, just, red) in CLASSE_MANUAL.items():
            if (chave in genericas) != rodada:
                continue
            if cab == chave or chave in premissa:
                return {"classe": c, "estado": est, "justificativa": just, "reducao": red}
    return {"classe": 3, "estado": "OPEN_MATH", "justificativa": "hipótese do ATK sem prova no kernel e sem teorema publicado identificado", "reducao": "—"}


def cmd_classes():
    aud = json.loads((PKG / "FINAL_ROOT.auditoria.json").read_text(encoding="utf-8"))
    cond = [e for e in aud["elos"] if e["veredito"] == "PASS_CONDICIONAL"]
    # ambiente inteiro (ATK + ATKExtra): a prova de uma hipótese pode estar em qualquer módulo compilado
    mods = ["ATK", "ATKExtra"]
    entrada, saida = GER / "classes_nomes.txt", GER / "classes_saida.json"
    entrada.write_text("\n".join(sorted({e["teorema"] for e in cond})) + "\n", encoding="utf-8")
    script = GER / "classes_hipoteses.lean"
    script.write_text("".join(f"import {m}\n" for m in mods) +
                      (KERNEL / "scripts" / "ClassesHipoteses.lean").read_text(encoding="utf-8"), encoding="utf-8")
    props = GER / "classes_props.txt"
    abertos = []
    if EXPORT.exists():
        abertos = sorted({e["nome"] for e in json.loads(EXPORT.read_text(encoding="utf-8"))["elos"]
                          if e["estado"] not in FECHA})
    props.write_text("\n".join(abertos) + "\n", encoding="utf-8")
    env = dict(os.environ, CLASSES_IN=str(entrada), CLASSES_OUT=str(saida), CLASSES_PROPS=str(props))
    r = sh(f"lake env lean {script}", env=env, check=False)
    if r.returncode != 0:
        sys.stderr.write(r.stdout[-3000:] + r.stderr[-3000:])
        raise SystemExit("classes falhou")
    bruto = json.loads(saida.read_text(encoding="utf-8"))
    res = {x["teorema"]: x for x in bruto["elos"]}
    registro_provados = [x for x in bruto["registro"] if x["provas_no_kernel"]]
    elos, hips = [], {}
    for e in cond:
        x = res[e["teorema"]]
        prem = []
        for p_ in x.get("premissas", []):
            if p_["tipo"] == "parametro":
                prem.append(dict(p_, classe="PARAMETRO"))
                continue
            if p_["provas_no_kernel"]:
                info = {"classe": 1, "estado": "CLOSED_MATH", "justificativa": "teorema com o mesmo enunciado no kernel, só axiomas padrão",
                        "reducao": "composição: " + ", ".join(p_["provas_no_kernel"])}
            else:
                info = classe_de(p_["premissa"], p_["cabeca"])
            prem.append(dict(p_, **info))
            if info["classe"] != "DIRECAO":
                h = hips.setdefault(p_["premissa"], dict(info, cabeca=p_["cabeca"], usada_por=[]))
                h["usada_por"].append(e["teorema"])
        reais = [p_ for p_ in prem if p_["classe"] not in ("PARAMETRO", "DIRECAO")]
        if not reais:
            situ = "INCONDICIONAL_NO_KERNEL"
            motivo = "só condições de parâmetro do próprio enunciado ou a obrigação como premissa (direção do elo)"
        else:
            pior = max(p_["classe"] for p_ in reais)
            situ = {1: "CLASSE_1", 2: "CLASSE_2", 3: "CLASSE_3"}[pior]
            motivo = "pior hipótese real: classe " + str(pior)
            if pior == 2 and all(p_["classe"] == 1 or p_["estado"] == "VERIFIED_EXTERNAL" for p_ in reais):
                situ = "FECHA_DADO_CERTIFICADO_EXTERNO"
                motivo = "única hipótese real restante tem certificado externo (VERIFIED_EXTERNAL); não fecha no kernel"
        comp = (x.get("composicao") or [{}])[0] if x.get("composicao") else {}
        elos.append({"teorema": e["teorema"], "alvo": e["alvo"], "modulo": e["modulo"], "situacao": situ,
                     "motivo": motivo, "premissas": prem, "composicao": comp})
    cont = {}
    for e in elos:
        cont[e["situacao"]] = cont.get(e["situacao"], 0) + 1
    out = {"schema": "mcore.final-root.classes.v1", "fonte": "FINAL_ROOT.auditoria.json",
           "commit_fontes": base_commit(), "lean": toolchain(), "mathlib": mathlib_rev(),
           "metodo": "scripts/ClassesHipoteses.lean: forallTelescopeReducing; premissa que menciona variável ligada antes dela = PARAMETRO; premissa fechada = hipótese real; classe 1 se o ambiente tem teorema com o mesmo enunciado (isDefEq redutível) e só axiomas padrão",
           "classes": {"CLASSE_1": "hipótese já provada no kernel: o elo fica incondicional por composição",
                       "CLASSE_2": "teorema publicado não formalizado: PROOF_REQUIRED",
                       "CLASSE_3": "hipótese aberta ou equivalente a uma obrigação: OPEN_MATH (não removível sem resolver)",
                       "INCONDICIONAL_NO_KERNEL": "nenhuma hipótese real: as premissas são condições de parâmetro do enunciado ou a obrigação (direção do elo)"},
           "contagem": cont, "total": len(elos),
           "hipoteses": {k: v for k, v in sorted(hips.items(), key=lambda kv: (str(kv[1]["classe"]), -len(kv[1]["usada_por"])))},
           "registro_ja_provado": registro_provados,
           "elos": elos}
    assert_sem_null(out)
    dump("FINAL_ROOT.classes.json", out)
    for f in (entrada, saida, script, props):
        f.unlink()
    print("classes ok:", cont, "registro já provado:", len(registro_provados))


# ---------------------------------------------------------------- artigo de submissão

ART = PKG / "publicacao"

BIB = r"""
\begin{thebibliography}{99}
\bibitem{lean4} L. de Moura, S. Ullrich. The Lean 4 theorem prover and programming language. \emph{Automated Deduction -- CADE 28}, LNCS 12699, Springer, 2021, 625--635.
\bibitem{mathlib} The mathlib Community. The Lean mathematical library. \emph{Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)}, 367--381.
\bibitem{clay} J. Carlson, A. Jaffe, A. Wiles (eds.). \emph{The Millennium Prize Problems}. Clay Mathematics Institute / American Mathematical Society, 2006.
\bibitem{nyman} B. Nyman. \emph{On some groups and semigroups of translations}. Tese, Uppsala, 1950.
\bibitem{beurling} A. Beurling. A closure problem related to the Riemann zeta-function. \emph{Proc. Nat. Acad. Sci. USA} 41 (1955), 312--314.
\bibitem{baez} L. Báez-Duarte. A strengthening of the Nyman--Beurling criterion for the Riemann hypothesis. \emph{Atti Accad. Naz. Lincei Cl. Sci. Fis. Mat. Natur. Rend. Lincei (9) Mat. Appl.} 14 (2003), 5--11.
\bibitem{burnol} J.-F. Burnol. A lower bound in an approximation problem involving the zeros of the Riemann zeta function. \emph{Adv. Math.} 170 (2002), 56--70.
\bibitem{vasyunin} V. I. Vasyunin. On a biorthogonal system associated with the Riemann hypothesis. \emph{Algebra i Analiz} 7 (1995), no. 3, 118--135; trad. \emph{St. Petersburg Math. J.} 7 (1996), 405--419.
\bibitem{edrei} A. Edrei. On the generating functions of totally positive sequences. II. \emph{J. Analyse Math.} 2 (1952), 104--109.
\bibitem{mauldin} R. D. Mauldin. A generalization of Fermat's last theorem: the Beal conjecture and prize problem. \emph{Notices Amer. Math. Soc.} 44 (1997), 1436--1437.
\bibitem{os} K. Osterwalder, R. Schrader. Axioms for Euclidean Green's functions. \emph{Comm. Math. Phys.} 31 (1973), 83--112.
\bibitem{belnap} N. D. Belnap. A useful four-valued logic. In J. M. Dunn, G. Epstein (eds.), \emph{Modern Uses of Multiple-Valued Logic}, Reidel, 1977, 5--37.
\end{thebibliography}
"""


def verb(txt):
    return "\\begin{Verbatim}\n" + tipo(txt).replace("\\end{Verbatim}", "\\end {Verbatim}") + "\n\\end{Verbatim}\n"


def cmd_artigo():
    ex, decls, elos, por_id, commit = carregar()
    vis = visoes(elos, decls)
    aud = json.loads((PKG / "FINAL_ROOT.auditoria.json").read_text(encoding="utf-8")) if (PKG / "FINAL_ROOT.auditoria.json").exists() else None
    pax = print_axioms_saida()
    ART.mkdir(exist_ok=True)
    G = []
    # 1. estados
    cont = {s_: sum(1 for e in elos if e["estado"] == s_) for s_ in ESTADOS}
    G.append(r"\begin{table}[h]\centering\begin{tabular}{lr}\toprule Estado & Elos \\ \midrule " +
             " ".join(f"{tex_esc(k)} & {v} \\\\" for k, v in cont.items() if v) + r"\bottomrule\end{tabular}" +
             r"\caption{Elos do registro por estado (exportação de \texttt{FINAL\_ROOT.lean}).}\end{table}")
    (ART / "estados.tex").write_text("\n".join(G) + "\n", encoding="utf-8")
    # 2. obrigações
    T = [r"\begin{longtable}{p{1.6cm}p{4.3cm}p{8.7cm}}\toprule $w_i$ & estado & elos abertos no fecho; falta (registro do kernel) \\ \midrule"]
    for o in ex["obrigacoes_terminais"]:
        T.append(tex_esc(o["nome"]) + " & " + tex_esc(o["estado"]) + " & " +
                 tex_esc(", ".join(faltantes(por_id, o["nome"])) + "; " + "; ".join(o["falta"])) + r" \\")
    T.append(r"\bottomrule\end{longtable}")
    (ART / "obrigacoes.tex").write_text("\n".join(T) + "\n", encoding="utf-8")
    # 3. resultados por problema
    R = []
    for p_ in PROBLEMAS[1:]:
        R.append(r"\subsection{" + tex_esc(NOME_PROBLEMA[p_]) + "}")
        grupos = [("Enunciado terminal e elos abertos", lambda e: e["estado"] not in FECHA),
                  ("Equivalências e reduções certificadas", lambda e: e["estado"] in ("VERIFIED", "CLOSED_MATH") and e["papel"] in ("equivalencia", "reducao", "descarga")),
                  ("Resultados parciais e habitantes", lambda e: e["estado"] in ("VERIFIED", "CLOSED_MATH", "CLOSED_FDE") and e["papel"] in ("prova", "habitante")),
                  ("Refutações (não habitantes)", lambda e: e["estado"] == "REFUTED"),
                  ("Critérios de refutação", lambda e: e["papel"] == "criterio_refutacao")]
        for titulo, f in grupos:
            sel = [e for e in elos if e["problema"] == p_ and f(e)]
            if not sel:
                continue
            R.append(r"\subsubsection*{" + tex_esc(titulo) + "}")
            for e in sel:
                d = decls[e["nome"]]
                cab = f"{e['id']} [{e['estado']}] {e['nome']} — {d['arquivo']}:{d['linha']}"
                if d.get("pr_origem"):
                    cab += f" — {d['pr_origem']} ({d['commit_origem'][:8]})"
                R.append(r"\noindent\textbf{" + tex_esc(e["id"]) + r"} \texttt{" + tex_esc(e["nome"]) + r"}\\ \small " +
                         tex_esc(cab.split(" — ", 1)[1]) + r"\normalsize")
                if e["nota"]:
                    R.append(r"\\ " + tex_esc(e["nota"]))
                if e["relacao"] not in ("NAO_APLICAVEL",):
                    R.append(r"\\ " + tex_esc(f"Relação com P: {e['relacao']}" + (f" ({', '.join(e['relacao_certificado'])})" if e["relacao_certificado"] else "")))
                R.append(verb(d["enunciado"] + ((" :=\n" + d["definicao"]) if d.get("definicao") else "")))
        subs = [x for x in ex["subelos_sem_nome"] if x["familia"].startswith(f"w_{p_}.")]
        if subs:
            R.append(r"\paragraph{Subelos sem declaração no kernel}\begin{itemize}" + "".join(
                r"\item " + tex_esc(f"{x['familia']}: {x['subelo']} [{x['estado']}] {x['nota']}") for x in subs) + r"\end{itemize}")
    (ART / "resultados.tex").write_text("\n".join(R) + "\n", encoding="utf-8")
    # 4. auditoria
    A = []
    if aud:
        A.append(r"\begin{table}[h]\centering\begin{tabular}{lrrr}\toprule Problema & PASS incondicional & PASS condicional & FAIL \\ \midrule")
        for alvo, c in sorted(aud["contagem"].items()):
            A.append(f"{tex_esc(alvo)} & {c.get('PASS_INCONDICIONAL', 0)} & {c.get('PASS_CONDICIONAL', 0)} & {c.get('FAIL', 0)} \\\\")
        A.append(r"\bottomrule\end{tabular}\caption{Auditoria do inventário automático de elos (" + tex_esc(aud["fonte"]) + r") contra o build atual.}\end{table}")
        A.append(tex_esc("Hipóteses que faltam aos elos condicionais (enunciados do ATK ou abertos na Mathlib), com o número de teoremas do inventário que dependem de cada uma. Hipóteses genéricas de parâmetro (desigualdades, igualdades, pertinência) fazem parte dos enunciados e não são lacunas; aparecem só no JSON."))
        A.append(tex_esc("Quando a hipótese é um elo do registro já fechado (por exemplo RH_Edrei, CLOSED_MATH), o teorema condicional é descarregado pela versão incondicional registrada."))
        A.append(r"\begin{longtable}{p{7.4cm}p{1.6cm}p{3.6cm}r}\toprule hipótese & classe & estado & teoremas \\ \midrule" + "".join(
            r"\texttt{\small " + tex_esc(h) + "}" + (tex_esc(f" ({v['elo_registro']}: {v['estado_registro']})") if v["elo_registro"] != "fora do registro" else "")
            + " & " + tex_esc(str(v.get("classe", "—"))[:14]) + " & " + tex_esc(v.get("estado_classe", "—")) + " & " + str(v["quantidade"]) + r" \\"
            for h, v in aud["hipoteses_que_faltam"].items()) + r"\bottomrule\end{longtable}")
        falhas = [e for e in aud["elos"] if e["veredito"] == "FAIL"]
        if falhas:
            A.append(r"\paragraph{Falhas}\begin{itemize}" + "".join(r"\item \texttt{" + tex_esc(e["teorema"]) + "}: " + tex_esc(e["motivo"]) for e in falhas) + r"\end{itemize}")
    (ART / "auditoria.tex").write_text("\n".join(A) + "\n", encoding="utf-8")
    # 4b. classes das hipóteses dos elos condicionais
    C = []
    cls_p = PKG / "FINAL_ROOT.classes.json"
    if cls_p.exists():
        cl = json.loads(cls_p.read_text(encoding="utf-8"))
        C.append(tex_esc("Cada premissa Prop de cada elo condicional foi separada no próprio Lean (scripts/ClassesHipoteses.lean): "
                         "premissa que menciona variável ligada antes dela é condição de parâmetro do enunciado; premissa fechada "
                         "é hipótese real. Classe 1: já provada no kernel (o elo fica incondicional por composição); classe 2: "
                         "teorema publicado não formalizado (PROOF_REQUIRED) ou certificado externo (VERIFIED_EXTERNAL, só "
                         "FermatLastTheorem); classe 3: aberta ou equivalente a uma obrigação."))
        C.append(r"\begin{table}[h]\centering\begin{tabular}{lr}\toprule situação & elos \\ \midrule " +
                 " ".join(f"{tex_esc(k)} & {v} \\\\" for k, v in sorted(cl["contagem"].items())) +
                 r"\bottomrule\end{tabular}\caption{Os " + str(cl["total"]) + r" elos condicionais da auditoria, por pior hipótese real.}\end{table}")
        C.append(r"\begin{longtable}{p{4.6cm}p{1.1cm}p{2.6cm}p{6.2cm}}\toprule hipótese & classe & estado & justificativa; redução \\ \midrule\endhead")
        for h, v in cl["hipoteses"].items():
            C.append(r"\texttt{\small " + tex_esc(h[:120]) + "} & " + tex_esc(str(v["classe"])) + " & " + tex_esc(v["estado"]) +
                     " & " + tex_esc(v["justificativa"] + "; " + v["reducao"]) + f" ({len(v['usada_por'])})" + r" \\")
        C.append(r"\bottomrule\end{longtable}")
        comp = [e for e in cl["elos"] if e.get("composicao")]
        if cl.get("registro_ja_provado"):
            C.append(r"\paragraph{Elos do registro já provados no ambiente}\begin{itemize}" + "".join(
                r"\item \texttt{\small " + tex_esc(x["enunciado"]) + "}: " + tex_esc(", ".join(x["provas_no_kernel"]))
                for x in cl["registro_ja_provado"]) + r"\end{itemize}")
        if comp:
            C.append(r"\paragraph{Composições}\begin{itemize}" + "".join(
                r"\item \texttt{\small " + tex_esc(e["teorema"]) + "}: " +
                tex_esc(("já existe como " + ", ".join(e["composicao"]["ja_existe_como"])) if e["composicao"]["ja_existe_como"]
                        else (e["composicao"]["gerado"] + (" (gerado, axiomas: " + ", ".join(e["composicao"]["axiomas_gerado"]) + ")"
                                                         if e["composicao"]["gerado_no_build"] else " (não gerado)")))
                for e in comp) + r"\end{itemize}")
    ext_p = sorted((REPO / "registro").glob("EXECUCOES_EXTERNAS_*.json"))
    if ext_p:
        ex_ = json.loads(ext_p[-1].read_text(encoding="utf-8"))
        C.append(r"\paragraph{Pacotes externos}" + tex_esc(ex_["regra"]) + r"\begin{itemize}" + "".join(
            r"\item " + tex_esc(f"{x['pacote']}: {x['estado']}; Lean {x['lean_do_pacote']}, Mathlib {x['mathlib_do_pacote'][:12]}; "
                                 f"{len(x['execucoes_com_sucesso'])} execução(ões) com sucesso no CI. {x['prova_de']}.")
            for x in ex_["pacotes"]) + r"\end{itemize}")
    rot_p = sorted((REPO / "registro").glob("ROTAS_PROPRIAS_*.json"))
    if rot_p:
        ro = json.loads(rot_p[-1].read_text(encoding="utf-8"))
        C.append(r"\paragraph{Rotas próprias e onde param}\begin{itemize}" + "".join(
            r"\item " + tex_esc(f"{x['frente']} [{x['estado']}]: {x['rota']}. Para em: {x['onde_para']}") for x in ro["rotas"])
            + r"\end{itemize}")
    cert_p = sorted((REPO / "registro").glob("CERTIFICADO_MATHLIB_*.json"))
    if cert_p:
        ce = json.loads(cert_p[-1].read_text(encoding="utf-8"))
        C.append(r"\paragraph{Certificado contra a Mathlib fixada}" + tex_esc(
            f"Lean {ce['lean']}, Mathlib {ce['mathlib_commit']}, sha256 do lake-manifest {ce['sha256_lake_manifest'][:16]}…: "
            f"{len(ce['declaracoes'])} declarações conferidas, todas com só os axiomas padrão: {ce['todas_ok']}."))
    (ART / "classes.tex").write_text("\n".join(C) + "\n", encoding="utf-8")
    # 5. reprodução
    P = [r"\begin{itemize}",
         r"\item " + tex_esc(f"Repositório: https://github.com/ShantiDraconis/M-Core, commit das fontes {commit}."),
         r"\item " + tex_esc(f"Lean {ex['lean_version']} ({toolchain()}), Mathlib {mathlib_rev()[:16]} (revisão completa no FINAL_ROOT.toml)."),
         r"\item " + tex_esc("Fonte canônica: atk-kernel/FINAL_ROOT/FINAL_ROOT.lean; gerador: atk-kernel/FINAL_ROOT/gerador/gen_final_root.py."),
         r"\end{itemize}", verb("cd atk-kernel\nlake build FINAL_ROOT\npython3 FINAL_ROOT/gerador/gen_final_root.py all\npython3 FINAL_ROOT/FINAL_ROOT.py verificar\npython3 FINAL_ROOT/FINAL_ROOT.py smt"),
         tex_esc("Saída de #print axioms dos teoremas terminais do pacote (build log):"),
         verb("\n".join(f"{k}: [{', '.join(v)}]" for k, v in sorted(pax.items()) if k.startswith("FINAL_ROOT.")))]
    (ART / "reproducao.tex").write_text("\n".join(P) + "\n", encoding="utf-8")
    # 6. apêndice: tabela completa
    Q = [r"\begin{longtable}{p{2.6cm}p{6.2cm}p{2.6cm}p{2.8cm}}\toprule id & declaração & estado & origem \\ \midrule\endhead"]
    for e in elos:
        d = decls[e["nome"]]
        Q.append(tex_esc(e["id"]) + r" & \texttt{\small " + tex_esc(e["nome"]) + "} & " + tex_esc(e["estado"]) + " & " +
                 tex_esc(f"{d['pr_origem']} {d['commit_origem'][:8]}") + r" \\")
    Q.append(r"\bottomrule\end{longtable}")
    (ART / "apendice_elos.tex").write_text("\n".join(Q) + "\n", encoding="utf-8")
    (ART / "referencias.tex").write_text(BIB, encoding="utf-8")
    meta = {"commit_fontes": commit, "elos": len(elos), "declaracoes": len(decls),
            "final_root_classical": ex["final_root_classical"],
            "habitantes": len(vis["habitantes"]), "nao_habitantes": len(vis["nao_habitantes"]), "leis": len(vis["leis"]),
            "auditoria": aud["contagem"] if aud else {}}
    (ART / "numeros.tex").write_text(
        "".join(f"\\newcommand{{\\FR{k.replace('_', '')}}}{{{tex_esc(str(v))}}}\n" for k, v in meta.items() if not isinstance(v, dict)),
        encoding="utf-8")
    xelatex(ART, "FINAL_ROOT_artigo")
    print("artigo ok")


def main():
    c = sys.argv[1] if len(sys.argv) > 1 else "all"
    if c == "build":
        cmd_build()
    elif c == "export":
        cmd_export()
    elif c == "gen":
        cmd_gen()
    elif c == "artigo":
        cmd_artigo()
    elif c == "auditoria":
        cmd_auditoria()
    elif c == "classes":
        cmd_classes()
    elif c == "auditoria-classes":
        cmd_auditoria_classes()
    elif c == "modulos":
        cmd_modulos()
    elif c == "subelos":
        cmd_subelos()
    elif c == "pdf":
        cmd_pdf()
    elif c == "sha":
        cmd_sha()
    elif c == "descargas":
        cmd_descargas()
    elif c == "all":
        if not (KERNEL / ".lake/build/lib/lean/FINAL_ROOT.olean").exists():
            cmd_build()
        cmd_export()
        cmd_modulos()
        cmd_gen()
        cmd_pdf()
        cmd_artigo()
        cmd_sha()
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
