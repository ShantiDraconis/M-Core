#!/usr/bin/env python3
"""OPEN_MATH e CLOSED_MATH como vetores que convergem (Veritas), com histórico por execução.

Para cada linha (terminal_gates.json) e cada peça dela (pontes, produtores, ligações em obligations.json):
  * vetor da peça = grau do status no registro (PROVADA_NO_KERNEL = 100, parciais = 50, aberta = 0);
  * LÓGICO da linha = ∧ das peças (mín. do pró, máx. do contra) — só vira booleano quando todas as peças são puras;
  * QUANTITATIVO da linha = média do pró das peças (%), a medida que sobe à medida que as peças fecham;
  * RESIDUAL da linha = as peças que ainda não estão em 100.
CLOSED_MATH = ∧ das 7 linhas (lógico), média (quantitativo), união (residual).
OPEN_MATH   = ¬CLOSED_MATH (troca pró e contra; quantitativo = 100 − o de CLOSED_MATH).
Por construção os dois convergem: o booleano de um só existe quando o do outro existe, e é a negação dele
(teorema `open_closed_convergem` em Veritas.lean). Se o auditor (universal_green.py) disser algo diferente do
vetor, o estado é COEXISTENTE e é relatado como alerta. Nada aqui emite certificado nem muda bandeira.

uso: convergencia.py --obrigacoes O.json --portoes T.json [--arquiteto A.json] [--censo C.json] --historico H.json
"""
import argparse
import datetime
import json
import os
import sys

STATUS = {"PROVADA_NO_KERNEL": (100, 0), "CLOSED": (100, 0), "PARCIAL_NO_MODELO_DO_LANE": (50, 0),
          "PARTE_DO_POSTO_NO_KERNEL": (50, 0), "PUBLICADA_NAO_FORMALIZADA": (50, 0), "OPEN_MATH": (0, 0),
          "NAO_EXISTE_NA_MATHLIB": (0, 0)}


def rel(pro, contra):
    c = min(pro, contra)
    return {"verdadeiro": pro - c, "falso": contra - c, "coexistente": c, "nada": 100 - max(pro, contra)}


def final(v):
    return True if v == (100, 0) else False if v == (0, 100) else None


def conj(vs):
    return (min(v[0] for v in vs), max(v[1] for v in vs)) if vs else (100, 0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--obrigacoes", required=True)
    ap.add_argument("--portoes", required=True)
    ap.add_argument("--arquiteto")
    ap.add_argument("--censo")
    ap.add_argument("--historico", required=True)
    a = ap.parse_args()
    reg = {o["id"]: o for o in json.load(open(a.obrigacoes, encoding="utf-8"))["obligations"]}
    linhas = {}
    for ln in json.load(open(a.portoes, encoding="utf-8")).get("lines", []):
        pecas = list(ln.get("bridges") or []) + list(ln.get("obligations") or [])
        if ln.get("linking"):
            pecas += ln["linking"] if isinstance(ln["linking"], list) else [ln["linking"]]
        vs = {p: STATUS.get(reg[p]["status"], (0, 0)) if p in reg else (0, 0) for p in pecas}
        logico = conj(list(vs.values()))
        quant = round(sum(v[0] for v in vs.values()) / len(vs)) if vs else 0
        linhas[ln["id"]] = {"pecas": {p: list(v) for p, v in vs.items()}, "logico": list(logico), "relatorio": rel(*logico),
                            "quantitativo": quant, "residual": [p for p, v in vs.items() if v != (100, 0)]}
    closed = conj([tuple(x["logico"]) for x in linhas.values()])
    opened = (closed[1], closed[0])
    q_closed = round(sum(x["quantitativo"] for x in linhas.values()) / len(linhas)) if linhas else 0
    residual = sorted({p for x in linhas.values() for p in x["residual"]})
    alerta = None
    if a.arquiteto and os.path.exists(a.arquiteto):
        aud = (json.load(open(a.arquiteto, encoding="utf-8")).get("auditor") or {})
        cm, om = aud.get("CLOSED_MATH"), aud.get("OPEN_MATH")
        if cm is not None and final(closed) is not None and bool(cm) != final(closed):
            alerta = f"COEXISTENTE: auditor CLOSED_MATH={cm}, vetor dá {final(closed)}"
        if om is not None and cm is not None and bool(om) == bool(cm):
            alerta = f"COEXISTENTE: auditor com OPEN_MATH={om} e CLOSED_MATH={cm} ao mesmo tempo"
    censo = None
    if a.censo and os.path.exists(a.censo):
        r = json.load(open(a.censo, encoding="utf-8")).get("resumo") or {}
        censo = {k: r.get(k) for k in ("arquivos_distintos", "testados", "teoremas_no_kernel", "por_estado")}
    agora = datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")
    ponto = {"em": agora,
             "CLOSED_MATH": {"logico": list(closed), "relatorio": rel(*closed), "booleano": final(closed), "quantitativo": q_closed},
             "OPEN_MATH": {"logico": list(opened), "relatorio": rel(*opened), "booleano": final(opened), "quantitativo": 100 - q_closed},
             "residual": residual, "censo": censo, "alerta": alerta}
    hist = json.load(open(a.historico, encoding="utf-8")) if os.path.exists(a.historico) else {"pontos": []}
    anterior = hist["pontos"][-1] if hist["pontos"] else None
    ponto["delta_quantitativo"] = q_closed - anterior["CLOSED_MATH"]["quantitativo"] if anterior else 0
    ponto["delta_teoremas_kernel"] = ((censo or {}).get("teoremas_no_kernel") or 0) - (((anterior or {}).get("censo") or {}).get("teoremas_no_kernel") or 0) if anterior else 0
    hist["pontos"] = (hist["pontos"] + [ponto])[-500:]
    hist["linhas"] = linhas
    tmp = a.historico + ".tmp"
    json.dump(hist, open(tmp, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    os.replace(tmp, a.historico)
    print("SHANTI_CONVERGENCIA " + json.dumps({
        "CLOSED_MATH": {"V/F/C/N": list(ponto["CLOSED_MATH"]["relatorio"].values()), "booleano": ponto["CLOSED_MATH"]["booleano"],
                        "quantitativo": q_closed},
        "OPEN_MATH": {"V/F/C/N": list(ponto["OPEN_MATH"]["relatorio"].values()), "booleano": ponto["OPEN_MATH"]["booleano"],
                      "quantitativo": 100 - q_closed},
        "linhas": {k: v["quantitativo"] for k, v in linhas.items()}, "residual": residual,
        "delta_quantitativo": ponto["delta_quantitativo"], "delta_teoremas_kernel": ponto["delta_teoremas_kernel"],
        "alerta": alerta, "certificate_issued": False}, ensure_ascii=False))


if __name__ == "__main__":
    sys.exit(main())
