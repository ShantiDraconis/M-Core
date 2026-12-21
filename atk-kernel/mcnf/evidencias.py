#!/usr/bin/env python3
"""Consolida, por obrigação, as evidências JSON espalhadas em todos os repositórios, branches e histórico varridos.

Para cada repositório (clone bare do diretor) lê TODOS os blobs `.json` alcançáveis por qualquer ref, em qualquer commit
dentro da profundidade clonada (`git rev-list --objects --all`), sem repetir blob. Um JSON entra quando cita uma
obrigação, ponte ou ligação do registro (O1m, O2, …, B1, …, L1, …) e tem marca de prova, refutação, certificado,
axiomas ou estado (OPEN_MATH/CLOSED_MATH). Cada evidência é classificada como:

  cita_prova_kernel   o JSON tem lista de axiomas só com propext, Classical.choice, Quot.sound e sinal de prova
                      ou compilação (é uma pista, não um certificado da obrigação)
  cita_refutacao      o JSON fala em refutação/contraexemplo (de rota ou da obrigação: o agente confere)
  numerico            verificação numérica/intervalar
  auditoria           o resto (registros, auditorias, planos)

e marcada `externa` quando depende de prova de fora do ShantiDraconis (grh-lean, prova externa).

O vetor de cada obrigação continua sendo o do REGISTRO (obligations.json, regras do Veritas): evidência JSON é
material para os agentes preencherem a lacuna, não prova. Nada aqui emite certificado nem muda bandeira terminal.

uso: evidencias.py --obrigacoes scripts/obligations.json --portoes scripts/terminal_gates.json --saida OUT.json REPO.git...
"""
import argparse
import json
import hashlib
import os
import re
import subprocess
import sys

PADRAO = {"propext", "Classical.choice", "Quot.sound"}
MARCAS = re.compile(r"OPEN_MATH|CLOSED_MATH|obligation|obriga|certific|axiom|PROVAD|PROVED|REFUT|kernel|produtor|producer",
                    re.I)
EXTERNA = re.compile(r"grh-lean|lsernau|prova[_ ]externa|PROVA_EXTERNA|external[_ ]proof", re.I)
STATUS = {"PROVADA_NO_KERNEL": (100, 0), "CLOSED": (100, 0), "PARCIAL_NO_MODELO_DO_LANE": (50, 0),
          "PARTE_DO_POSTO_NO_KERNEL": (50, 0), "PUBLICADA_NAO_FORMALIZADA": (50, 0), "OPEN_MATH": (0, 0),
          "NAO_EXISTE_NA_MATHLIB": (0, 0)}
MAX_BLOB = 2 * 1024 * 1024


def relatorio(pro, contra):
    c = min(pro, contra)
    return {"verdadeiro": pro - c, "falso": contra - c, "coexistente": c, "nada": 100 - max(pro, contra)}


def git(repo, *args, entrada=None):
    return subprocess.run(["git", "-C", repo, *args], input=entrada, capture_output=True, check=False)


def blobs_json(repo, ext=".json", cached=None):
    r = git(repo, "rev-list", "--objects", "--all")
    caminhos = {}
    for linha in r.stdout.decode("utf-8", "replace").splitlines():
        sha, _, caminho = linha.partition(" ")
        if caminho.endswith(ext) and sha not in caminhos:
            caminhos[sha] = caminho
    if not caminhos:
        return {}
    tam = git(repo, "cat-file", "--batch-check", entrada="\n".join(caminhos).encode())
    ok = []
    for linha in tam.stdout.decode().splitlines():
        p = linha.split()
        if len(p) == 3 and p[1] == "blob" and int(p[2]) <= MAX_BLOB:
            ok.append(p[0])
    cached = cached or {}
    conteudo = {sha: None for sha in ok if sha in cached}
    ok = [sha for sha in ok if sha not in cached]
    if ok:
        r = git(repo, "cat-file", "--batch", entrada="\n".join(ok).encode())
        dados, i = r.stdout, 0
        while i < len(dados):
            fim = dados.index(b"\n", i)
            sha, tipo, n = dados[i:fim].decode().split()
            n = int(n)
            conteudo[sha] = dados[fim + 1:fim + 1 + n].decode("utf-8", "replace")
            i = fim + 1 + n + 1
    return {sha: (caminhos[sha], txt) for sha, txt in conteudo.items()}


def classificar(txt):
    axs = []
    for m in re.finditer(r"depends on axioms: \[([^\]]*)\]|\"axioms\"\s*:\s*\[([^\]]*)\]", txt):
        corpo = m.group(1) if m.group(1) is not None else m.group(2)
        axs.append({a.strip().strip("'\"") for a in corpo.split(",") if a.strip()})
    padrao = bool(axs) and all(a <= PADRAO for a in axs)
    if re.search(r"REFUT|contraexemplo|counterexample", txt, re.I) and not re.search(r"PROVAD|PROVED|build_errors\"?\s*:\s*0", txt):
        tipo = "cita_refutacao"
    elif padrao and re.search(r"PROVAD|PROVED|CERTIFIED|build_errors\"?\s*:\s*0|\"ok\"\s*:\s*true", txt, re.I):
        tipo = "cita_prova_kernel"
    elif re.search(r"interval|Arb\b|FLINT|numeric|numéric|numeric", txt, re.I):
        tipo = "numerico"
    else:
        tipo = "auditoria"
    return tipo, padrao if axs else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--obrigacoes", required=True)
    ap.add_argument("--portoes", required=True)
    ap.add_argument("--saida", required=True)
    ap.add_argument("--max-por-obrigacao", type=int, default=60)
    ap.add_argument("repos", nargs="*")
    a = ap.parse_args()
    reg = json.load(open(a.obrigacoes, encoding="utf-8"))
    portoes = json.load(open(a.portoes, encoding="utf-8"))
    obrig = {o["id"]: o for o in reg["obligations"]}
    id_re = re.compile(r"(?<![A-Za-z0-9_])(" + "|".join(sorted(map(re.escape, obrig), key=len, reverse=True)) + r")(?![A-Za-z0-9_])")
    por_linha = {}
    for ln in portoes.get("lines", []):
        pecas = list(ln.get("bridges") or []) + list(ln.get("obligations") or [])
        if ln.get("linking"):
            pecas += ln["linking"] if isinstance(ln["linking"], list) else [ln["linking"]]
        por_linha[ln["id"]] = pecas
    cache_path = os.path.join(os.path.dirname(a.saida), "evidencias-cache.json")
    with open(__file__, "rb") as fonte:
        versao = hashlib.sha256(fonte.read() + json.dumps(sorted(obrig)).encode()).hexdigest()
    try:
        with open(cache_path, encoding="utf-8") as f:
            anterior = json.load(f)
        cache = anterior["blobs"] if anterior["versao"] == versao else {}
    except (OSError, ValueError, KeyError, TypeError):
        cache = {}
    novo_cache = {}
    hits = misses = 0
    ev = {k: [] for k in obrig}
    lidos, por_repo = 0, []
    for repo in a.repos:
        nome = repo.rstrip("/").split("/")[-1]
        try:
            blobs = blobs_json(repo, cached=cache | novo_cache)
        except Exception as e:  # noqa: BLE001
            por_repo.append({"repo": nome, "erro": str(e)[:200]})
            continue
        usados = 0
        for sha, (caminho, txt) in blobs.items():
            lidos += 1
            if sha in novo_cache or sha in cache:
                dados = novo_cache.get(sha, cache.get(sha))
                hits += 1
            else:
                misses += 1
                ids = sorted(set(id_re.findall(txt))) if MARCAS.search(txt) else []
                dados = []
                if ids:
                    tipo, padrao = classificar(txt)
                    externa = bool(EXTERNA.search(txt))
                    for k in ids:
                        m = re.search(r"(?<![A-Za-z0-9_])" + re.escape(k) + r"(?![A-Za-z0-9_])", txt)
                        ini = max(0, m.start() - 120) if m else 0
                        dados.append([k, tipo, padrao, externa, re.sub(r"\s+", " ", txt[ini:ini + 300])])
            novo_cache[sha] = dados
            if dados:
                usados += 1
            for k, tipo, padrao, externa, trecho in dados:
                ev[k].append({"repo": nome, "caminho": caminho, "blob": sha[:12], "tipo": tipo,
                              "axiomas_padrao": padrao, "externa": bool(externa or EXTERNA.search(caminho)),
                              "trecho": trecho})
        por_repo.append({"repo": nome, "json_lidos": len(blobs), "json_com_obrigacao": usados})
    tmp = cache_path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump({"versao": versao, "blobs": novo_cache}, f, ensure_ascii=False, separators=(",", ":"))
    os.replace(tmp, cache_path)
    ordem = {"cita_prova_kernel": 0, "cita_refutacao": 1, "numerico": 2, "auditoria": 3}
    saida = {"obrigacoes": {}, "por_linha": por_linha, "repos": por_repo, "json_lidos": lidos, "delta": {"cache_hits": hits, "blobs_reprocessados": misses},
             "nota": "vetor = registro (obligations.json); evidências JSON são material para os agentes, não prova",
             "certificate_issued": False}
    for k, o in obrig.items():
        pro, contra = STATUS.get(o["status"], (0, 0))
        lista = sorted(ev[k], key=lambda e: (e["externa"], ordem[e["tipo"]], e["repo"], e["caminho"]))
        cont = {}
        for e in lista:
            cont[e["tipo"]] = cont.get(e["tipo"], 0) + 1
        saida["obrigacoes"][k] = {"problema": o["problem"], "tipo": o["kind"], "status": o["status"],
                                  "enunciado": o.get("lean", ""), "vetor": [pro, contra], "relatorio": relatorio(pro, contra),
                                  "lacuna": pro < 100, "n_evidencias": len(lista), "por_tipo": cont,
                                  "internas": sum(1 for e in lista if not e["externa"]),
                                  "evidencias": lista[:a.max_por_obrigacao]}
    json.dump(saida, open(a.saida, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    resumo = {k: {"status": v["status"], "V/F/C/N": list(v["relatorio"].values()), "evidencias": v["n_evidencias"],
                  "internas": v["internas"], "citam_prova_kernel": v["por_tipo"].get("cita_prova_kernel", 0),
                  "citam_refutacao": v["por_tipo"].get("cita_refutacao", 0)}
              for k, v in saida["obrigacoes"].items() if v["lacuna"]}
    print("SHANTI_EVIDENCIAS_SUMMARY " + json.dumps({"json_lidos": lidos, "cache_hits": hits, "blobs_reprocessados": misses, "lacunas": resumo, "certificate_issued": False},
                                                     ensure_ascii=False))


if __name__ == "__main__":
    sys.exit(main())
