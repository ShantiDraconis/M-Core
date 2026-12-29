#!/usr/bin/env python3
"""Plano do delta por módulo: o que cada módulo do delta tem e por que está nele.

uso (de atk-kernel/, depois de gerar_delta.py e gerar_lotes.py): python3 -I gate/plano_delta.py

Lê gate/delta_modules.txt (rodada), gate/delta_fora_desta_rodada.txt (se existir), gate/delta_lotes.json,
../registro/KERNEL_DELTA.json e audits/provenance.json e grava gate/delta_plano.json, sem nulos. Cada módulo leva:
  arquivo, sha256 do arquivo, fecho_sha256 (o mesmo cálculo de gate/delta_lotes.py: sha256 de cada módulo do fecho
  de imports ATK e do gate/PIN.sha256), motivo (NUNCA_COMPILADO, FONTE_MUDOU, FECHO_MUDOU), lote, último resultado
  do kernel (estado, commit, se o fecho é o mesmo) e estado_plano:
  JA_JULGADO  → o kernel já julgou este sha256 com este fecho_sha256: não recompilar;
  PENDENTE    → entra na rodada (gate/delta_lotes.json);
  FORA_DA_RODADA → no delta, mas fora da rodada aprovada.
Não executa nada e não muda o registro.
"""
import hashlib
import json
import os
import re

IMPORT = re.compile(r"^import\s+(ATK(?:\.[\w']+)+)", re.M)
KD = json.load(open("../registro/KERNEL_DELTA.json", encoding="utf-8"))["modulos"]
PROV = json.load(open("audits/provenance.json", encoding="utf-8"))["files"]
LOTES = json.load(open("gate/delta_lotes.json", encoding="utf-8"))
_f = {}


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest() if os.path.exists(p) else "ausente"


def ler(p):
    return open(p, encoding="utf-8", errors="replace").read() if os.path.exists(p) else ""


def arq(m):
    return "ATK/" + m[4:].replace(".", "/") + ".lean"


def fecho_sha256(m):
    if m not in _f:
        vistos, pilha = set(), [m]
        while pilha:
            x = pilha.pop()
            if x in vistos:
                continue
            vistos.add(x)
            pilha += IMPORT.findall(ler(arq(x)))
        h = hashlib.sha256()
        for x in sorted(vistos):
            h.update(f"{x} {sha(arq(x))}\n".encode())
        h.update(("PIN " + sha("gate/PIN.sha256")).encode())
        _f[m] = h.hexdigest()
    return _f[m]


def lista(p):
    if not os.path.exists(p):
        return []
    return [l.strip() for l in open(p, encoding="utf-8") if l.strip() and not l.startswith("#")]


def main():
    rodada, fora = lista("gate/delta_modules.txt"), lista("gate/delta_fora_desta_rodada.txt")
    lote_de = {x["modulo"]: l["lote"] for l in LOTES["lotes"] for x in l["modulos"]}
    mods = []
    for m in rodada + [x for x in fora if x not in rodada]:
        a = arq(m)
        s, fs = sha(a), fecho_sha256(m)
        r = KD.get(m) if isinstance(KD.get(m), dict) else {}
        hist = [h for h in r.get("historico", [r] if r else []) if isinstance(h, dict)]
        julgado = [h for h in hist if h.get("estado") in ("COMPILADO", "FALHOU")
                   and h.get("sha256") == s and h.get("fecho_sha256") == fs]
        if PROV.get(a) == s or any(h.get("sha256") == s for h in hist):
            motivo = "FECHO_MUDOU"
        elif hist or a in PROV:
            motivo = "FONTE_MUDOU"
        else:
            motivo = "NUNCA_COMPILADO"
        ult = hist[-1] if hist else {}
        estado = "JA_JULGADO" if julgado else ("PENDENTE" if m in rodada else "FORA_DA_RODADA")
        mods.append({
            "modulo": m, "arquivo": "atk-kernel/" + a, "sha256": s, "fecho_sha256": fs, "motivo": motivo,
            "lote": lote_de.get(m, 0), "estado_plano": estado,
            "ultimo_resultado_kernel": {
                "estado": str(ult.get("estado", "SEM_RESULTADO")),
                "commit_fonte": str(ult.get("commit_fonte", "sem commit")),
                "mesmo_sha256": bool(ult) and ult.get("sha256") == s,
                "mesmo_fecho": bool(ult) and ult.get("fecho_sha256") == fs,
            },
        })
    cont = {}
    for x in mods:
        cont[x["estado_plano"]] = cont.get(x["estado_plano"], 0) + 1
    mot = {}
    for x in mods:
        mot[x["motivo"]] = mot.get(x["motivo"], 0) + 1
    out = {"schema": "mcore.gate.v1/plano", "pin": sha("gate/PIN.sha256"),
           "regra": "um módulo só é recompilado se o par (sha256, fecho_sha256) nunca foi julgado pelo kernel",
           "fontes": ["gate/delta_modules.txt", "gate/delta_fora_desta_rodada.txt", "gate/delta_lotes.json",
                      "registro/KERNEL_DELTA.json", "atk-kernel/audits/provenance.json"],
           "resumo": {"total": len(mods), "por_estado": cont, "por_motivo": mot}, "modulos": mods}
    json.dump(out, open("gate/delta_plano.json", "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(json.dumps(out["resumo"], ensure_ascii=False))


if __name__ == "__main__":
    main()
