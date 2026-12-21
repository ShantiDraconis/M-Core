#!/usr/bin/env python3
"""Lista mínima para o kernel: só módulos ATK novos ou alterados desde o último congelamento auditado.

Compara o sha256 atual de cada ATK/**/*.lean com audits/provenance.json (fontes auditadas, 8.920 teoremas
certificados). O que já passou pelo kernel com a mesma fonte não volta para a lista. Módulos que importam a
prova externa (ATKExterno.lean) ficam fora. Escreve gate/delta_modules.txt (um módulo por linha).
Observação: sem cache de .olean no serviço, o Lake ainda reconstrói as dependências já aceitas para poder
compilar o delta; elas não são reauditadas (o modo `delta` só audita a lista).

uso (de atk-kernel/): python3 -I gate/gerar_delta.py
"""
import hashlib
import json
import os
import re

prov = json.load(open("audits/provenance.json", encoding="utf-8"))["files"]
externos = set(re.findall(r"^import\s+(\S+)", open("ATKExterno.lean", encoding="utf-8").read(), re.M))
delta = []
for raiz, _, arqs in os.walk("ATK"):
    for a in arqs:
        if not a.endswith(".lean"):
            continue
        f = os.path.join(raiz, a)
        mod = f[:-5].replace("/", ".")
        if mod in externos:
            continue
        if prov.get(f) != hashlib.sha256(open(f, "rb").read()).hexdigest():
            delta.append(mod)
open("gate/delta_modules.txt", "w").write("\n".join(sorted(delta)) + "\n")
print(f"{len(delta)} módulos novos ou alterados desde a auditoria gravada")
