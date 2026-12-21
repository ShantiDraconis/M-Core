#!/usr/bin/env python3
"""Lista mínima para o kernel: só módulos ATK novos ou alterados desde o último congelamento auditado.

Compara o sha256 atual de cada ATK/**/*.lean com audits/provenance.json (fontes auditadas, 8.920 teoremas
certificados). O que já passou pelo kernel com a mesma fonte não volta para a lista. Módulos que importam a
prova externa (ATKExterno.lean) ficam fora. Com --evidencia (registro/RAILWAY_KERNEL_EVIDENCE.json, PR #219),
também ficam fora os módulos COMPILADO_NO_KERNEL cujo sha256 gravado é igual ao da fonte atual: já compilaram no
Railway com os mesmos pins e o mesmo fecho de imports. Esses vão para gate/delta_compilado_railway.txt; ainda falta
o #print axioms por teorema para VERIFIED, então não são aceitos aqui, só não recompilam.
Escreve gate/delta_modules.txt (um módulo por linha; linhas com # são ignoradas pelo modo delta).
Observação: sem cache de .olean no serviço, o Lake ainda reconstrói as dependências já aceitas para poder
compilar o delta; elas não são reauditadas (o modo `delta` só audita a lista).

uso (de atk-kernel/): python3 -I gate/gerar_delta.py [--evidencia ../registro/RAILWAY_KERNEL_EVIDENCE.json]
"""
import argparse
import hashlib
import json
import os
import re

ap = argparse.ArgumentParser()
ap.add_argument("--evidencia")
args = ap.parse_args()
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
compilados, origem = [], ""
if args.evidencia:
    ev = json.load(open(args.evidencia, encoding="utf-8"))
    origem = f"{os.path.basename(args.evidencia)} (base {ev['base'][:12]})"
    sha = {m: hashlib.sha256(open("ATK/" + m[4:].replace(".", "/") + ".lean", "rb").read()).hexdigest() for m in delta}
    ok = {x["modulo"] for x in ev["modulos"]
          if x["estado"] == "COMPILADO_NO_KERNEL" and x["modulo"] in sha and x.get("sha256_atual") == sha[x["modulo"]]}
    compilados = sorted(ok)
    delta = [m for m in delta if m not in ok]
cab = f"# {len(delta)} módulos sem auditoria gravada nem build válido no Railway" + (f"; evidência: {origem}" if origem else "")
open("gate/delta_modules.txt", "w").write(cab + "\n" + "\n".join(sorted(delta)) + "\n")
if args.evidencia:
    open("gate/delta_compilado_railway.txt", "w").write(
        f"# {len(compilados)} módulos já compilados no Railway com a fonte atual ({origem}); falta só o #print axioms\n"
        + "\n".join(compilados) + "\n")
print(f"{len(delta)} módulos a compilar; {len(compilados)} já compilados no Railway (fora do build)")
