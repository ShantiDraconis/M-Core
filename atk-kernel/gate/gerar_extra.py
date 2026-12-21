#!/usr/bin/env python3
"""ATKExtra.lean: raiz de todos os módulos ATK que nenhum alvo alcança (fora do fecho de ATK.lean), menos os que
importam, direta ou transitivamente, um módulo de ATKExterno.lean (prova externa). Rodar após cada merge de main.

uso (de atk-kernel/): python3 -I gate/gerar_extra.py
"""
import os
import re

CAB = """/-
  Raiz dos módulos ATK que nenhum alvo compilava (fora de ATK.lean e dos globs do workflow).
  `lake build ATKExtra` compila todos; o build padrão (`ATK`) não muda.
  Gerado por gate/gerar_extra.py: módulos não alcançados por ATK.lean, menos os que importam prova externa.
-/"""


def imps(p):
    return re.findall(r"^import\s+(\S+)", open(p, encoding="utf-8").read(), re.M) if os.path.exists(p) else []


def fecho(m):
    v, pilha = set(), [m]
    while pilha:
        for x in imps(pilha.pop().replace(".", "/") + ".lean"):
            if x.startswith("ATK") and x not in v:
                v.add(x)
                pilha.append(x)
    return v


todos = {os.path.join(r, a)[:-5].replace("/", ".") for r, _, fs in os.walk("ATK") for a in fs if a.endswith(".lean")}
ext = set(imps("ATKExterno.lean"))
orfaos = sorted(m for m in todos - fecho("ATK") - ext if not (fecho(m) & ext))
open("ATKExtra.lean", "w", encoding="utf-8").write(CAB + "\n" + "".join(f"import {m}\n" for m in orfaos))
print(f"{len(orfaos)} módulos em ATKExtra")
