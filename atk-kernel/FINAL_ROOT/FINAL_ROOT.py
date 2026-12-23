#!/usr/bin/env python3
"""FINAL_ROOT.py — operadores sobre o índice universal FINAL_ROOT.json.

Não decide estados: lê o que o kernel exportou (FINAL_ROOT.lean → lean-export.json → FINAL_ROOT.json).

  python3 FINAL_ROOT.py resumo                 # estado clássico, contagem por estado, wᵢ e elos faltantes
  python3 FINAL_ROOT.py elo RH.1               # um elo (id) com enunciado, arquivo:linha, axiomas, depende
  python3 FINAL_ROOT.py nome ATK.MapaLacunas.rh_edrei   # índice reverso: nome Lean → elos
  python3 FINAL_ROOT.py cadeia w_RH            # fecho de dependência de um elo, com estados
  python3 FINAL_ROOT.py faltam                 # todos os elos abertos (não fechados)
  python3 FINAL_ROOT.py verificar              # sha256, sem NULL, CLOSED_MATH só com certificado, axiomas padrão
  python3 FINAL_ROOT.py smt                    # roda FINAL_ROOT.smt2 em z3 (instrumento)
"""
import hashlib
import json
import sys
from pathlib import Path

PKG = Path(__file__).resolve().parent
FECHA = {"VERIFIED", "CLOSED_MATH", "REFUTED", "CLOSED_FDE"}
PADRAO = {"propext", "Classical.choice", "Quot.sound"}


def indice():
    return json.loads((PKG / "FINAL_ROOT.json").read_text(encoding="utf-8"))


def axiomas():
    return json.loads((PKG / "FINAL_ROOT.axioms.json").read_text(encoding="utf-8"))


def por_id(ix):
    return {e["id"]: e for e in ix["elos"]}


def fecho(ix, i):
    P = por_id(ix)
    vistos, pilha = [], list(P[i]["depende"])
    while pilha:
        x = pilha.pop()
        if x not in vistos:
            vistos.append(x)
            pilha.extend(P[x]["depende"])
    return vistos


def resumo():
    ix = indice()
    print("FINAL_ROOT_CLASSICAL:", ix["final_root_classical"], "| terminal_certified:", ix["terminal_certified"])
    print("contagem:", {k: v for k, v in ix["contagem_por_estado"].items() if v})
    for o in ix["obrigacoes_terminais"]:
        print(f"  {o['nome']:8} {o['estado']:18} faltam: {', '.join(o['faltam_elos']) or '—'}")


def elo(i):
    ix = indice()
    e = por_id(ix)[i]
    ax = axiomas()["por_declaracao"]
    print(json.dumps(dict(e, axiomas=ax.get(e["nome"], [])), ensure_ascii=False, indent=2))


def nome(n):
    ix = indice()
    print(json.dumps(ix["por_nome"].get(n, []), ensure_ascii=False))


def cadeia(i):
    ix = indice()
    P = por_id(ix)
    for x in [i] + fecho(ix, i):
        print(f"{x:28} {P[x]['estado']:22} {P[x]['nome']}")


def faltam():
    for e in indice()["elos"]:
        if e["estado"] not in FECHA:
            print(f"{e['id']:12} {e['estado']:22} {e['nome']}")


def sem_null(o, c="$"):
    if o is None:
        raise AssertionError(f"NULL em {c}")
    if isinstance(o, dict):
        for k, v in o.items():
            sem_null(v, f"{c}.{k}")
    elif isinstance(o, list):
        for k, v in enumerate(o):
            sem_null(v, f"{c}[{k}]")


def verificar():
    erros = []
    shaf = PKG / "FINAL_ROOT.sha256"
    for linha in shaf.read_text().splitlines():
        h, rel = linha.split("  ", 1)
        p = (PKG / rel).resolve()
        if not p.exists():
            erros.append(f"ausente: {rel}")
            continue
        if hashlib.sha256(p.read_bytes()).hexdigest() != h:
            erros.append(f"sha diverge: {rel}")
    for f in PKG.glob("FINAL_ROOT*.json"):
        try:
            sem_null(json.loads(f.read_text(encoding="utf-8")), f.name)
        except AssertionError as ex:
            erros.append(str(ex))
    ix = indice()
    for e in ix["elos"]:
        if e["estado"] in FECHA and not e["certificado_no_kernel"]:
            erros.append(f"{e['id']}: {e['estado']} sem certificado do kernel")
    for n, axs in axiomas()["por_declaracao"].items():
        if set(axs) - PADRAO:
            erros.append(f"{n}: axiomas {sorted(set(axs) - PADRAO)}")
    print("OK" if not erros else "\n".join(erros))
    return 0 if not erros else 1


def smt():
    import z3
    ctx = z3.Context()
    out = z3.Z3_eval_smtlib2_string(ctx.ref(), (PKG / "FINAL_ROOT.smt2").read_text(encoding="utf-8"))
    res = [l.strip() for l in out.splitlines() if l.strip() in ("sat", "unsat", "unknown")]
    print(f"registro consistente: {res[0] if res else '?'} | FINAL_ROOT_CLASSICAL = 7/7 com o registro: "
          f"{res[1] if len(res) > 1 else '?'}")
    return 0 if res[:2] == ["sat", "unsat"] else 1


if __name__ == "__main__":
    a = sys.argv[1:] or ["resumo"]
    f = {"resumo": resumo, "elo": elo, "nome": nome, "cadeia": cadeia, "faltam": faltam,
         "verificar": verificar, "smt": smt}[a[0]]
    r = f(*a[1:])
    sys.exit(r or 0)
