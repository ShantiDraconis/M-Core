#!/usr/bin/env python3
"""Divide o delta do kernel (gate/delta_modules.txt) em lotes por camada de dependência.

Cada módulo recebe a profundidade da cadeia de imports DENTRO do delta (0 = nenhum import ATK do delta);
a ordem global é topológica (profundidade, depois pasta, depois nome), e os lotes são cortes contíguos dessa
ordem com ~12 módulos (máximo 15). Assim, toda dependência do delta vem antes, no mesmo lote ou num anterior.
Cada módulo grava `depende_no_delta`: se uma dessas falhar, o modo delta pula o módulo como
BLOQUEADO_POR_DEPENDENCIA (sem gastar build) e segue com os independentes.

uso (de atk-kernel/): python3 -I gate/gerar_lotes.py [--alvo 12] [--maximo 15]
"""
import argparse
import json
import math
import os
import re

ap = argparse.ArgumentParser()
ap.add_argument("--alvo", type=int, default=12)
ap.add_argument("--maximo", type=int, default=15)
args = ap.parse_args()

delta = [l.strip() for l in open("gate/delta_modules.txt", encoding="utf-8") if l.strip() and not l.startswith("#")]
D = set(delta)


def arquivo(m):
    return "ATK/" + m[4:].replace(".", "/") + ".lean"


IMP = {}


def imports(m):
    if m not in IMP:
        p = arquivo(m)
        IMP[m] = ([x for x in re.findall(r"^import\s+(\S+)", open(p, encoding="utf-8").read(), re.M) if x.startswith("ATK.")]
                  if os.path.exists(p) else [])
    return IMP[m]


def fecho(m):
    vistos, pilha = set(), list(imports(m))
    while pilha:
        x = pilha.pop()
        if x not in vistos:
            vistos.add(x)
            pilha.extend(imports(x))
    return vistos


dep = {m: sorted(fecho(m) & D) for m in delta}
prof = {}


def profundidade(m, caminho=()):
    if m in caminho:
        raise SystemExit("ciclo de imports no delta: " + " -> ".join(caminho + (m,)))
    if m not in prof:
        prof[m] = 1 + max((profundidade(x, caminho + (m,)) for x in dep[m]), default=-1)  # fecho transitivo no delta, não só imports diretos
    return prof[m]


ordem = sorted(delta, key=lambda m: (profundidade(m), m.rsplit(".", 1)[0], m))
n = max(1, math.ceil(len(ordem) / args.alvo))
while math.ceil(len(ordem) / n) > args.maximo:
    n += 1
tam = [len(ordem) // n + (1 if i < len(ordem) % n else 0) for i in range(n)]
lotes, i = [], 0
for k, t in enumerate(tam, 1):
    mods = ordem[i:i + t]
    i += t
    lotes.append({"lote": k, "n_modulos": len(mods),
                  "profundidades": sorted({prof[m] for m in mods}),
                  "modulos": [{"modulo": m, "arquivo": "atk-kernel/" + arquivo(m), "profundidade": prof[m],
                               "depende_no_delta": dep[m]} for m in mods]})
pos = {m: k for k, l in enumerate(lotes) for m in (x["modulo"] for x in l["modulos"])}
assert all(pos[d] <= pos[m] for m in delta for d in dep[m]), "dependência depois do dependente"
ATK_fora = sorted(set().union(*(fecho(m) for m in delta)) - D)
saida = {"schema": "mcore.gate.v1/lotes", "fonte": "gate/delta_modules.txt", "total": len(delta),
         "regra": "ordem topológica; dependências do delta sempre antes; falha de dependência bloqueia só os dependentes",
         "dependencias_ATK_fora_do_delta": len(ATK_fora), "lotes": lotes}
open("gate/delta_lotes.json", "w", encoding="utf-8").write(json.dumps(saida, ensure_ascii=False, indent=1) + "\n")
print(json.dumps([(l["lote"], l["n_modulos"], l["profundidades"]) for l in lotes]))
