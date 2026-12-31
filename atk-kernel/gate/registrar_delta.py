#!/usr/bin/env python3
"""Checkpoint do delta: lê as linhas DELTA_* (delta.jsonl do gate ou o log do Railway) e grava
registro/KERNEL_DELTA.json, sem apagar nada que já esteja lá. Rodar após cada lote e commitar o arquivo.

- resultado por módulo (o último resultado real para aquele sha256), com histórico de todas as tentativas;
- resumo e lista de correções de cada lote;
- COMPILADO = compilou e o kernel aceitou o arquivo; não é VERIFIED (isso exige a prova designada com axiomas
  padrão e o fecho de imports, como no registro único); BLOQUEADO e NAO_EXECUTADO não são falhas do módulo.

- arquivo que não existe mais na árvore vira ARQUIVO_REMOVIDO (ultimo_resultado guarda o estado anterior;
  substituido_por aponta o módulo de mesmo nome que o kernel aceitou, quando há um só).

uso (da raiz do repositório): python3 -I atk-kernel/gate/registrar_delta.py [LOG] [--commit SHA]
"""
import argparse
import json
import os
import time

REAIS = ("COMPILADO", "FALHOU", "BLOQUEADO_POR_DEPENDENCIA", "NAO_EXECUTADO_TETO_LOTE")
ap = argparse.ArgumentParser()
ap.add_argument("log", nargs="?", default="", help="sem LOG: só reavalia o que já está gravado")
ap.add_argument("--commit", default="desconhecido")
ap.add_argument("--saida", default="registro/KERNEL_DELTA.json")
a = ap.parse_args()


def _pino(commit):
    """Lean e Mathlib com que o commit compila: lean-toolchain e rev da mathlib no lake-manifest.json."""
    import subprocess

    def ler(caminho):
        if commit != "desconhecido":
            r = subprocess.run(["git", "show", f"{commit}:{caminho}"], capture_output=True, text=True)
            if r.returncode == 0:
                return r.stdout
        return open(caminho, encoding="utf-8").read() if os.path.exists(caminho) else None
    lean, man = ler("atk-kernel/lean-toolchain"), ler("atk-kernel/lake-manifest.json")
    rev = next((p.get("rev") for p in json.loads(man)["packages"] if p.get("name") == "mathlib"), None) if man else None
    return {"lean": lean.strip() if lean else "DESCONHECIDO", "mathlib": rev or "DESCONHECIDO"}


PINO = _pino(a.commit)

reg = json.load(open(a.saida, encoding="utf-8")) if os.path.exists(a.saida) else {
    "schema": "mcore.registro.v1/kernel-delta",
    "regra": "COMPILADO não é VERIFIED; só o kernel move um estado; nenhuma linha é apagada",
    "modulos": {}, "lotes": [], "paradas": []}
novos = 0
for linha in (open(a.log, encoding="utf-8", errors="replace") if a.log else []):
    for tipo in ("DELTA_RESULT ", "DELTA_LOTE_RESULT ", "DELTA_PARADO "):
        k = linha.find(tipo)
        if k < 0:
            continue
        d = json.loads(linha[k + len(tipo):])
        d["commit_fonte"] = a.commit
        if tipo == "DELTA_RESULT ":
            d.setdefault("pino", PINO)
            if d["estado"] not in REAIS:
                continue
            m = reg["modulos"].setdefault(d["modulo"], {"historico": []})
            if d in m["historico"]:
                continue
            m["historico"].append(d)
            atual = {x: d[x] for x in d if x != "commit_fonte"}
            if m.get("estado") == "COMPILADO" and m.get("sha256") == d["sha256"] and d["estado"] != "COMPILADO":
                continue  # um resultado aceito pelo kernel para a mesma fonte não é rebaixado
            m.update(atual, commit_fonte=a.commit)
            novos += 1
        elif tipo == "DELTA_LOTE_RESULT ":
            if d not in reg["lotes"]:
                reg["lotes"].append(d)
        elif d not in reg["paradas"]:
            reg["paradas"].append(d)
# arquivo que saiu da árvore: o resultado fica no histórico, mas não é mais algo a corrigir
nomes_por_cauda = {}
for n in reg["modulos"]:
    nomes_por_cauda.setdefault(n.rsplit(".", 1)[-1], []).append(n)
for n, m in reg["modulos"].items():
    arq = m.get("arquivo", "")
    if not arq or os.path.exists(arq):
        continue
    if m.get("estado") != "ARQUIVO_REMOVIDO":
        m["ultimo_resultado"] = m.get("estado")
        m["estado"] = "ARQUIVO_REMOVIDO"
    subs = [x for x in nomes_por_cauda[n.rsplit(".", 1)[-1]] if x != n
            and reg["modulos"][x].get("estado") == "COMPILADO" and os.path.exists(reg["modulos"][x].get("arquivo", ""))]
    if len(subs) == 1:
        m["substituido_por"] = subs[0]
cont = {}
for m in reg["modulos"].values():
    cont[m["estado"]] = cont.get(m["estado"], 0) + 1
reg["resumo"] = {"atualizado_em": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "contagem": cont,
                 "corrigir": sorted(n for n, m in reg["modulos"].items() if m["estado"] == "FALHOU"),
                 "sem_print_axioms": sorted(n for n, m in reg["modulos"].items() if m.get("sem_print_axioms"))}
os.makedirs(os.path.dirname(a.saida), exist_ok=True)
with open(a.saida + ".tmp", "w", encoding="utf-8") as f:
    json.dump(reg, f, ensure_ascii=False, indent=1)
    f.write("\n")
os.replace(a.saida + ".tmp", a.saida)
print(json.dumps({"novos": novos, **reg["resumo"]}, ensure_ascii=False))
