#!/usr/bin/env python3
"""Camada do atrito (eixo C, lote 003), separada do critério de fechamento clássico.

Lê as definições de `Veritas` que estão no lote 003 (mcnf/trabalho/lote-003/MC05.json, campo lean) e o registro
único (registro/GLOBAL_STATE.json) e escreve registro/ATRITO.json com:
  * operadores: tabelas de ¬, ∧, ∨, consenso, acúmulo, designado e atrito sobre {V, F, Ambos, Nada, I},
    recalculadas aqui pelas mesmas definições (Grau zero < meio < um; neg troca pró e contra; e = (mín pró,
    máx contra); ou = (máx pró, mín contra); atrito(p, c) = (c − p, p − c) = ¬x − x);
  * leis: as declarações `theorem` do lote 003, com o estado de kernel (nenhuma tem resultado gravado);
  * não trivialidade: `nao_explode` (p ∧ ¬p designado não implica tudo), com o modelo Ambos/F;
  * por obrigação: vetor (pró, contra), atrito, se está no eixo (pró = contra, atrito parado) e os lemas candidatos
    que o atrito gera: só onde o atrito não se anula; cada candidato é uma premissa aberta de uma rota, em Lean.
Nada aqui muda estado de obrigação: candidato gerado pelo atrito é hipótese de trabalho até o kernel aceitar.

uso (da raiz): python3 -I atk-kernel/mcnf/atrito.py
"""
import hashlib
import json
import os
import re

RAIZ = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LOTE = os.path.join(RAIZ, "atk-kernel/mcnf/trabalho/lote-003/MC05.json")
ESTADO = os.path.join(RAIZ, "registro/GLOBAL_STATE.json")
TSV = os.path.join(RAIZ, "atk-kernel/audits/auditoria_axiomas.tsv")
GRAU = {"zero": 0, "meio": 1, "um": 2}
VAL = {"V": (2, 0), "F": (0, 2), "Ambos": (2, 2), "Nada": (0, 0), "I": (1, 1)}
NOME = {v: k for k, v in VAL.items()}


def nome(x):
    return NOME.get(x, f"({x[0]},{x[1]})")


def neg(x):
    return (x[1], x[0])


def e(x, y):
    return (min(x[0], y[0]), max(x[1], y[1]))


def ou(x, y):
    return (max(x[0], y[0]), min(x[1], y[1]))


def consenso(x, y):
    return (min(x[0], y[0]), min(x[1], y[1]))


def acumulo(x, y):
    return (max(x[0], y[0]), max(x[1], y[1]))


def atrito(p, c):
    return (c - p, p - c)


def blob(caminho):
    d = open(caminho, "rb").read()
    return hashlib.sha1(b"blob %d\0" % len(d) + d).hexdigest()


def main():
    lote = json.load(open(LOTE, encoding="utf-8"))
    lean = lote["returned"]["resposta"]["lean"]
    kernel = {l.split("\t")[2] for l in open(TSV, encoding="utf-8") if l.startswith("TEOREMA\t")}
    leis = []
    for m in re.finditer(r"^theorem\s+(\S+)\s*(.*)$", lean, re.M):
        nome_t = m.group(1)
        leis.append({"teorema": nome_t, "enunciado": m.group(2)[:200],
                     "estado": "VERIFIED" if any(k.endswith("." + nome_t) for k in kernel if "Veritas" in k)
                     else "VERIFICATION_REQUIRED",
                     "resultado_kernel": "sem resultado gravado em audits/auditoria_axiomas.tsv"})
    els = list(VAL)
    tab = lambda f: {a: {b: nome(f(VAL[a], VAL[b])) for b in els} for a in els}  # noqa: E731
    operadores = {"neg": {a: nome(neg(VAL[a])) for a in els}, "e": tab(e), "ou": tab(ou),
                  "consenso": tab(consenso), "acumulo": tab(acumulo),
                  "designado": {a: VAL[a][0] == 2 for a in els},
                  "atrito": {a: list(atrito(*VAL[a])) for a in els},
                  "eixo": {a: VAL[a][0] == VAL[a][1] for a in els}}
    explode = [{"p": a, "q": q} for a in els for q in els
               if e(VAL[a], neg(VAL[a]))[0] == 2 and VAL[q][0] != 2]
    estado = json.load(open(ESTADO, encoding="utf-8"))
    por_obrigacao = {}
    for oid, o in estado["obrigacoes"].items():
        p, c = o["vetor"]["verdadeiro"] + o["vetor"]["coexistente"], o["vetor"]["falso"] + o["vetor"]["coexistente"]
        a = atrito(p, c)
        cand = []
        if a != (0, 0) and o["estado"] not in ("VERIFIED", "CLOSED_MATH"):
            for r in o["tentativa_prova"]:
                for prem in r["premissas_abertas"]:
                    cand.append({"enunciado_lean": prem, "origem": {k: r[k] for k in ("teorema", "repo", "ramo", "arquivo")
                                                                    if k in r},
                                 "estado": "PROOF_REQUIRED", "tentativa_prova": [], "tentativa_refutacao": []})
            if not cand:
                cand.append({"enunciado_lean": o["enunciado_lean"], "origem": {"registro": oid, "referencia": o["referencia"]},
                             "estado": "PROOF_REQUIRED", "tentativa_prova": [], "tentativa_refutacao": []})
        vistos, ded = set(), []
        for x in cand:
            if x["enunciado_lean"] not in vistos:
                vistos.add(x["enunciado_lean"])
                ded.append(x)
        por_obrigacao[oid] = {"estado": o["estado"], "vetor_pro_contra": [p, c], "atrito": list(a),
                              "no_eixo": a == (0, 0), "candidatos_gerados": len(ded), "candidatos": ded[:10]}
    saida = {
        "schema": "mcore.registro.v1/atrito",
        "fonte": {"lote_003": {"arquivo": "atk-kernel/mcnf/trabalho/lote-003/MC05.json", "blob": blob(LOTE)},
                  "registro": {"arquivo": "registro/GLOBAL_STATE.json", "blob": blob(ESTADO)}},
        "separado_do_fechamento": "esta camada não muda estado: CLOSED_MATH segue o portão do kernel",
        "operadores": operadores, "leis": leis,
        "nao_trivialidade": {"teorema": "nao_explode",
                             "presente_no_lote": bool(re.search(r"^theorem\s+nao_explode\b", lean, re.M)),
                             "enunciado": "¬ ∀ p q : Ev, designado (e p (neg p)) = true → designado q = true",
                             "modelos_calculados": explode,
                             "estado": "VERIFICATION_REQUIRED"},
        "por_obrigacao": por_obrigacao,
        "resumo": {"leis": len(leis), "obrigacoes_no_eixo": sum(v["no_eixo"] for v in por_obrigacao.values()),
                   "obrigacoes_com_atrito": sum(not v["no_eixo"] for v in por_obrigacao.values()),
                   "candidatos_total": sum(v["candidatos_gerados"] for v in por_obrigacao.values())},
    }
    open(os.path.join(RAIZ, "registro/ATRITO.json"), "w", encoding="utf-8").write(
        json.dumps(saida, ensure_ascii=False, indent=1) + "\n")
    print(json.dumps(saida["resumo"], ensure_ascii=False))
    print({k: v["candidatos_gerados"] for k, v in por_obrigacao.items() if v["candidatos_gerados"] or not v["no_eixo"]})


if __name__ == "__main__":
    main()
