#!/usr/bin/env python3
"""Lista mínima para o kernel: só módulos ATK novos ou alterados desde o último congelamento auditado.

Compara o sha256 atual de cada ATK/**/*.lean com audits/provenance.json (fontes auditadas, 8.920 teoremas
certificados). O que já passou pelo kernel com a mesma fonte não volta para a lista. Módulos que importam a
prova externa (ATKExterno.lean) ficam fora. Com --evidencia (registro/RAILWAY_KERNEL_EVIDENCE.json, PR #219),
também ficam fora os módulos COMPILADO_NO_KERNEL cujo sha256 gravado é igual ao da fonte atual: já compilaram no
Railway com os mesmos pins e o mesmo fecho de imports. Esses vão para gate/delta_compilado_railway.txt; ainda falta
o #print axioms por teorema para VERIFIED, então não são aceitos aqui, só não recompilam.
Com --compilado-em COMMIT --modulos A,B (build com sucesso registrado no Railway naquele commit, com o
#print axioms nos logs): ficam fora os módulos cujo arquivo, todo o fecho de imports ATK e os pins
(lean-toolchain, lake-manifest.json, lakefile.toml) têm o mesmo blob em COMMIT e na árvore atual.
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
import subprocess

ap = argparse.ArgumentParser()
ap.add_argument("--evidencia")
ap.add_argument("--compilado-em", action="append", default=[], help="COMMIT=ModA,ModB (repetível)")
ap.add_argument("--registro", help="../registro/KERNEL_DELTA.json: tira os COMPILADO cujo commit_fonte tem o mesmo "
                "arquivo, fecho de imports e pins que a árvore atual (não recompila o que o kernel já aceitou)")
ap.add_argument("--fecho", action="store_true", help="inclui módulos com fonte auditada cujo fecho de imports ATK "
                "mudou desde o selo (o resultado antigo valia para dependências que já não existem)")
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
def blobs(commit):
    out = subprocess.run(["git", "ls-tree", "-r", commit, "--", "."], capture_output=True, text=True, check=True).stdout
    return {l.split("\t")[1]: l.split()[2] for l in out.splitlines()}


def fecho_atk(m):
    v, pilha = set(), [m]
    while pilha:
        a = "ATK/" + pilha.pop()[4:].replace(".", "/") + ".lean"
        for x in (re.findall(r"^import\s+(\S+)", open(a, encoding="utf-8").read(), re.M) if os.path.exists(a) else []):
            if x.startswith("ATK.") and x not in v:
                v.add(x)
                pilha.append(x)
    return v


atual = blobs("HEAD")
por_fecho = []
if args.fecho:
    def _sha(a):
        return hashlib.sha256(open(a, "rb").read()).hexdigest() if os.path.exists(a) else ""
    for raiz, _, arqs in os.walk("ATK"):
        for a in arqs:
            f = os.path.join(raiz, a)
            mod = f[:-5].replace("/", ".")
            if not a.endswith(".lean") or mod in delta or mod in externos:
                continue
            fe = ["ATK/" + x[4:].replace(".", "/") + ".lean" for x in fecho_atk(mod)]
            if any(prov.get(g) != _sha(g) for g in fe):
                delta.append(mod)
                por_fecho.append(mod)
PINS = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
compilados, origens = [], []


def pin(commit, p):
    """Conteúdo de um pin; no lakefile, sem as raízes ATKExtra e ATKExterno (só acrescentam alvos, não mudam opções)."""
    t = subprocess.run(["git", "show", f"{commit}:./{p}"], capture_output=True, text=True).stdout
    if p == "lakefile.toml":
        t = "\n".join(l for l in t.splitlines() if l.strip() and not l.lstrip().startswith("#"))
        # raízes extras só com nome (ATKExtra, ATKExterno, ATKClosureAudit...) acrescentam alvos e não mudam opções
        # e também as de outra biblioteca com srcDir/roots próprios (ex.: FINAL_ROOT): opções de um [[lean_lib]]
        # valem só para ela, então não mudam como o ATK compila
        t = re.sub(r'\[\[lean_lib\]\]\s*name\s*=\s*"(?!ATK")[^"\n]+"(?:\s*(?!\[\[)[^\n]*)*?\s*(?=\[\[|\Z)', "", t)
    return t.strip()


def tirar(commit, mods, rotulo):
    """Tira do delta os módulos cujo arquivo e fecho de imports ATK (e os pins) são idênticos em commit e HEAD."""
    antes = blobs(commit)
    if any(pin(commit, p) != pin("HEAD", p) for p in PINS):
        print(f"{commit[:12]}: pins diferentes, evidência ignorada")
        return
    tirados = []
    for m in mods:
        if m not in delta:
            continue
        arqs = ["ATK/" + x[4:].replace(".", "/") + ".lean" for x in {m} | fecho_atk(m)]
        if all(antes.get(a) and antes.get(a) == atual.get(a) for a in arqs):
            delta.remove(m)
            tirados.append(m)
        else:
            print(f"{m}: fonte ou fecho de imports mudou desde {commit[:12]}; continua no delta")
    if tirados:
        compilados.extend(tirados)
        origens.append(f"{rotulo} em {commit[:12]} ({len(tirados)})")


if args.evidencia:
    ev = json.load(open(args.evidencia, encoding="utf-8"))
    tirar(ev["base"], [x["modulo"] for x in ev["modulos"] if x["estado"] == "COMPILADO_NO_KERNEL"],
          os.path.basename(args.evidencia))
for item in args.compilado_em:
    commit, _, mods = item.partition("=")
    tirar(commit, mods.split(","), "build com sucesso no Railway")
if args.registro:
    grupos = {}
    for m, r in json.load(open(args.registro, encoding="utf-8"))["modulos"].items():
        c = r.get("commit_fonte", "")
        if r.get("estado") == "COMPILADO" and re.fullmatch(r"[0-9a-f]{40}", c):
            grupos.setdefault(c, []).append(m)
    for c, mods in sorted(grupos.items()):
        if subprocess.run(["git", "cat-file", "-e", c + "^{commit}"], capture_output=True).returncode:
            print(f"{c[:12]}: commit ausente do clone; evidência ignorada")
            continue
        tirar(c, mods, "KERNEL_DELTA")
origem = "; ".join(origens)
cab = f"# {len(delta)} módulos sem auditoria gravada nem build válido no Railway" + (f"; evidência: {origem}" if origem else "")
open("gate/delta_modules.txt", "w").write(cab + "\n" + "\n".join(sorted(delta)) + "\n")
if compilados:
    open("gate/delta_compilado_railway.txt", "w").write(
        f"# {len(compilados)} módulos já compilados no Railway com a fonte atual ({origem}); falta só o #print axioms\n"
        + "\n".join(sorted(compilados)) + "\n")
print(f"{len(delta)} módulos a compilar ({len(set(por_fecho) & set(delta))} só por fecho de imports alterado); "
      f"{len(compilados)} já compilados no Railway (fora do build)")
