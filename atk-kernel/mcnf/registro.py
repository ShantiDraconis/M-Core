#!/usr/bin/env python3
"""Atualiza o registro compartilhado a partir das saídas do ciclo (Shanti Draconis).

Lê o GLOBAL_STATE.json do repositório (semente), as saídas mais recentes do diretor (arquiteto, fechamento,
evidências), o histórico de convergência e o resultado dos lotes manuais; grava
<estado>/registro/GLOBAL_STATE.json e imprime SHANTI_REGISTRO. Não escreve no GitHub: sessões com
acesso de escrita sincronizam o arquivo para registro/ no repositório.

Uso (da raiz do repositório): python3 atk-kernel/mcnf/registro.py <MCORE_STATE_DIR>
"""
import glob
import json
import os
import shutil
import sys
import time


def ultimo(padrao):
    arqs = sorted(glob.glob(padrao), key=os.path.getmtime)
    if not arqs:
        return None
    try:
        return json.load(open(arqs[-1]))
    except (OSError, ValueError):
        return None


def main(estado):
    semente = json.load(open("registro/GLOBAL_STATE.json"))
    d = os.path.join(estado, "diretor")
    arq, fech, evid = ultimo(f"{d}/arquiteto-*.json"), ultimo(f"{d}/fechamento-*.json"), ultimo(f"{d}/evidencias-*.json")
    conv = ultimo(os.path.join(estado, "convergencia.json"))
    g = dict(semente)
    g["fonte"] = "ciclo do Railway (registro.py)"
    if arq and isinstance(arq.get("auditor"), dict):
        g["auditor_kernel"] = {k: arq["auditor"].get(k) for k in
                               ("LINES_GREEN", "BRIDGES_IN_KERNEL", "PRODUCERS_OPEN", "LINKINGS_OPEN", "CLOSED_MATH", "FINAL_ROOT")}
    if fech:
        g["composicao_textual"] = {"False_estabelecido": fech.get("inconsistencia", {}).get("False_estabelecido"),
                                   "fecham": [l for l, x in fech.get("por_linha", {}).items() if x.get("fecha")],
                                   "filtros": fech.get("filtros")}
    if evid and isinstance(evid.get("lacunas"), dict):
        vet = {k: v.get("V/F/C/N") for k, v in evid["lacunas"].items()}
        for lac in g.get("lacunas", []):
            if lac["id"] in vet:
                lac["V/F/C/N"] = vet[lac["id"]]
    if conv:
        hist = conv.get("pontos", conv) if isinstance(conv, dict) else conv
        g["convergencia"] = hist[-1] if isinstance(hist, list) and hist else hist
    lotes = {}
    for v in glob.glob(os.path.join(estado, "manual", "*", "verificacao.json")):
        try:
            r = json.load(open(v))
            lotes[os.path.basename(os.path.dirname(v))] = {x["job"]: x["estado"] for x in r.get("resultados", [])}
        except (OSError, ValueError, KeyError):
            pass
    if lotes:
        g["lotes_manuais"] = lotes
    g["FINAL_ROOT"]["testemunha_construida"] = False
    os.makedirs(os.path.join(estado, "registro"), exist_ok=True)
    try:
        uso = shutil.disk_usage(estado)
        g["volume"] = {"livre_mb": uso.free // 2**20, "total_mb": uso.total // 2**20}
    except OSError:
        pass
    destino = os.path.join(estado, "registro", "GLOBAL_STATE.json")
    with open(destino + ".tmp", "w", encoding="utf-8") as f:
        json.dump(g, f, ensure_ascii=False, indent=1)
        f.flush()
        os.fsync(f.fileno())
    os.replace(destino + ".tmp", destino)
    if "--historico" in sys.argv:
        # Uma linha por ciclo, para sempre: o estado de cada execução fica preservado.
        with open(os.path.join(estado, "registro", "historico.jsonl"), "a") as h:
            etapa = next((a.split("=", 1)[1] for a in sys.argv if a.startswith("--etapa=")), "fim")
            h.write(json.dumps({"quando": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "etapa": etapa,
                                "auditor": g.get("auditor_kernel"),
                                "lacunas": {l["id"]: l["V/F/C/N"] for l in g.get("lacunas", [])},
                                "composicao": g.get("composicao_textual"), "convergencia": g.get("convergencia"),
                                "lotes": g.get("lotes_manuais"), "volume": g.get("volume")}, ensure_ascii=False) + "\n")
            h.flush()
            os.fsync(h.fileno())
    print("SHANTI_REGISTRO " + json.dumps({"auditor": g.get("auditor_kernel"), "lotes": lotes,
                                           "composicao": g.get("composicao_textual"),
                                           "testemunha_FINAL_ROOT": False}, ensure_ascii=False))


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    main(args[0] if args else os.environ.get("MCORE_STATE_DIR", "/data/agentes"))
