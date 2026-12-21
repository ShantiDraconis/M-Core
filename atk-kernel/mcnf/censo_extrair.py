#!/usr/bin/env python3
"""Extrai, sem repetir, todo arquivo `.lean` alcançável em todos os repositórios, branches e histórico varridos.

Grava <saida>/lean/<blob>.lean e <saida>/indice.json ([{blob, repo, caminho, bytes}]); o censo (censo.mjs) compila
esses arquivos no kernel aos poucos, a cada ciclo. Nada aqui emite certificado.
uso: censo_extrair.py --saida DIR REPO.git...
"""
import argparse
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from evidencias import blobs_json  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--saida", required=True)
    ap.add_argument("repos", nargs="*")
    a = ap.parse_args()
    os.makedirs(os.path.join(a.saida, "lean"), exist_ok=True)
    caminho_ind = os.path.join(a.saida, "indice.json")
    indice = {}
    if os.path.exists(caminho_ind):
        for e in json.load(open(caminho_ind, encoding="utf-8")):
            indice[e["blob"]] = e
    novos = 0
    for repo in a.repos:
        nome = repo.rstrip("/").split("/")[-1]
        for sha, (caminho, txt) in blobs_json(repo, ".lean").items():
            if sha in indice:
                continue
            arq = os.path.join(a.saida, "lean", sha + ".lean")
            with open(arq, "w", encoding="utf-8") as f:
                f.write(txt)
            indice[sha] = {"blob": sha, "repo": nome, "caminho": caminho, "bytes": len(txt.encode())}
            novos += 1
    json.dump(sorted(indice.values(), key=lambda e: (e["repo"] != "M-Core.git", e["repo"], e["caminho"])),
              open(caminho_ind, "w", encoding="utf-8"), ensure_ascii=False)
    print("SHANTI_CENSO_EXTRAIDO " + json.dumps({"arquivos_lean_distintos": len(indice), "novos": novos}))


if __name__ == "__main__":
    sys.exit(main())
