#!/usr/bin/env python3
"""Evidência de kernel já existente nos builds do Railway, cruzada com a fonte atual (sem compilar nada).

Entrada: registro/RAILWAY_BUILDS_BRUTOS.json (linhas "Built ATK.X" lidas dos logs, por implantação e commit).
Para cada módulo construído num commit C, a evidência vale para a base B só se:
  1. lean-toolchain, lake-manifest.json e lakefile.toml de C são idênticos aos de B (mesmo Lean e mesma Mathlib);
  2. o arquivo do módulo e todo o seu fecho de imports ATK têm o mesmo blob em C e em B;
  3. a fonte em B não contém sorry, admit, native_decide nem declaração axiom (fora de comentários).
Estado gravado: COMPILADO_NO_KERNEL (compilou sem erro, fonte e fecho inalterados). Não é VERIFIED do registro:
VERIFIED continua exigindo o #print axioms gravado por teorema. O que muda é que o módulo não precisa voltar ao
build: só falta a auditoria de axiomas por teorema, que o gate pode fazer sobre o .olean ou num build de auditoria.

uso (da raiz do repositório): python3 -I atk-kernel/mcnf/evidencia_railway.py [BASE=HEAD] [DELTA=atk-kernel/gate/delta_modules.txt]
"""
import hashlib
import json
import os
import re
import subprocess
import sys

BASE = sys.argv[1] if len(sys.argv) > 1 else "HEAD"
DELTA = sys.argv[2] if len(sys.argv) > 2 else "atk-kernel/gate/delta_modules.txt"
PINS = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")


def git(*a, ok=False):
    r = subprocess.run(["git"] + list(a), capture_output=True, text=True)
    if r.returncode and not ok:
        raise SystemExit(f"git {' '.join(a)}: {r.stderr.strip()}")
    return r.stdout


def garantir(commit):
    if subprocess.run(["git", "cat-file", "-e", commit], capture_output=True).returncode:
        git("fetch", "-q", "--depth=1", "origin", commit)


def arvore(c):
    out = {}
    for linha in git("ls-tree", "-r", c, "--", "atk-kernel/ATK").splitlines():
        meta, p = linha.split("\t")
        out[p] = meta.split()[2]
    return out


def pins(c):
    return {f: git("rev-parse", f"{c}:atk-kernel/{f}", ok=True).strip() for f in PINS}


def caminho(m):
    return "atk-kernel/" + m.replace(".", "/") + ".lean"


_imp = {}


def imports(blob):
    if blob not in _imp:
        _imp[blob] = re.findall(r"^import\s+(ATK\.\S+)", git("cat-file", "-p", blob), re.M)
    return _imp[blob]


def fecho(t, m):
    vistos, pilha = set(), [m]
    while pilha:
        x = pilha.pop()
        if x in vistos:
            continue
        vistos.add(x)
        if caminho(x) in t:
            pilha += imports(t[caminho(x)])
    return vistos


def limpo(blob):
    c = re.sub(r"/-.*?-/", "", git("cat-file", "-p", blob), flags=re.S)
    c = re.sub(r"--.*", "", c)
    f = [w for w in ("sorry", "admit", "native_decide") if re.search(rf"\b{w}\b", c)]
    if re.search(r"^\s*axiom\s", c, re.M):
        f.append("axiom")
    return f


def main():
    bruto = json.load(open("registro/RAILWAY_BUILDS_BRUTOS.json", encoding="utf-8"))
    base = git("rev-parse", BASE).strip()
    bt, bp = arvore(base), pins(base)
    arvores = {}
    por_modulo = {}
    for item in bruto["construidos"]:
        imp = bruto["implantacoes"][item["implantacao"]]
        c = imp["commit"]
        if c not in arvores:
            garantir(c)
            arvores[c] = (arvore(c), pins(c))
        t, p = arvores[c]
        m = item["modulo"]
        reg = {"commit": c, "implantacao": item["implantacao"], "servico": imp["servico"]}
        if caminho(m) not in bt:
            reg["estado"] = "AUSENTE_NA_BASE"
        elif p != bp:
            reg["estado"] = "PINS_DIFERENTES"
            reg["pins_diferentes"] = sorted(k for k in PINS if p[k] != bp[k])
        else:
            dif = sorted(x for x in fecho(t, m) if t.get(caminho(x)) != bt.get(caminho(x)))
            reg["fecho_imports"] = len(fecho(t, m))
            if dif:
                reg["estado"] = "FONTE_OU_FECHO_MUDOU"
                reg["mudaram"] = dif[:10]
            else:
                reg["estado"] = "COMPILADO_NO_KERNEL"
        por_modulo.setdefault(m, []).append(reg)
    itens = []
    for m in sorted(por_modulo):
        regs = por_modulo[m]
        validos = [r for r in regs if r["estado"] == "COMPILADO_NO_KERNEL"]
        estado = "COMPILADO_NO_KERNEL" if validos else sorted({r["estado"] for r in regs})[0]
        bloqueio = []
        if validos:
            bloqueio = limpo(bt[caminho(m)])
            if bloqueio:
                estado = "COMPILADO_COM_PENDENCIA_NA_FONTE"
        item = {"modulo": m, "estado": estado, "builds": len(regs)}
        if caminho(m) in bt:
            item["sha256_atual"] = hashlib.sha256(git("cat-file", "-p", bt[caminho(m)]).encode()).hexdigest()
        if validos:
            item["evidencia"] = validos[0]
        if bloqueio:
            item["pendencias_na_fonte"] = bloqueio
        itens.append(item)
    compilados = {i["modulo"] for i in itens if i["estado"] == "COMPILADO_NO_KERNEL"}
    todos = sorted(p[len("atk-kernel/"):-5].replace("/", ".") for p in bt)
    resumo = {
        "modulos_ATK_na_base": len(todos),
        "modulos_com_build_nos_logs": len(itens),
        "compilados_no_kernel_validos_para_a_base": len(compilados),
        "sem_evidencia_de_build": len(todos) - len(compilados),
    }
    if os.path.exists(DELTA):
        delta = open(DELTA).read().split()
        resumo["delta_original"] = len(delta)
        resumo["delta_ja_compilado"] = sorted(m for m in delta if m in compilados)
        resumo["delta_restante"] = sorted(m for m in delta if m not in compilados)
    saida = {
        "schema": "mcore.registro.v1/evidencia-railway",
        "base": base,
        "regra": "COMPILADO_NO_KERNEL: build sem erro no Railway, com pins iguais e fonte e fecho de imports idênticos à base; não substitui o #print axioms por teorema exigido por VERIFIED",
        "resumo": resumo,
        "modulos": itens,
    }
    json.dump(saida, open("registro/RAILWAY_KERNEL_EVIDENCE.json", "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print(json.dumps({k: (v if not isinstance(v, list) else len(v)) for k, v in resumo.items()}, ensure_ascii=False))


if __name__ == "__main__":
    main()
