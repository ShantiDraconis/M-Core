#!/usr/bin/env python3
"""Monta os conjuntos de teste: calibração (teoremas já provados, prova escondida) e alvo (bloqueios)."""
import json, sys, hashlib, random
sys.path.insert(0, '/home/claude/motor')
import motor_binario as MB

dump = [json.loads(l) for l in open(sys.argv[1]) if l.strip()]
status = json.load(open(sys.argv[2]))
bloq = json.load(open(sys.argv[3]))
K = int(sys.argv[4]) if len(sys.argv) > 4 else 16
NCAL = int(sys.argv[5]) if len(sys.argv) > 5 else 60
built = {m for m, v in status.items() if v == 0}
corpus = MB.preparar([d for d in dump if d["m"] in built])
byname = {d["n"]: d for d in corpus}
by_t = {}
for d in corpus:
    by_t.setdefault(d["t"], []).append(d["n"])
mods_all = sorted(built)


def resolve(n):
    if n in byname:
        return byname[n]
    tail = [d for d in corpus if d["n"].endswith("." + n.split(".")[-1]) and n.split(".")[-2] in d["n"]]
    return tail[0] if len(tail) == 1 else None


# ---------------- alvo: bloqueios matemáticos com enunciado
alvos, fora = [], []
for x in bloq["itens"]:
    if x["tipo"] not in ("ELO_FINAL_ROOT_ABERTO", "HIPOTESE_NOMEADA", "OBRIGACAO_REGISTRO"):
        continue
    expr = x.get("nome_lean") or (x["id"] if x["tipo"] == "HIPOTESE_NOMEADA" else x["falta"])
    heads = [w for w in expr.replace("(", " ").replace(")", " ").split() if "." in w or w[:1].isupper()]
    rs = [resolve(h) if h.startswith("ATK.") else None for h in heads]
    if not heads or any(r is None for h, r in zip(heads, rs) if h.startswith("ATK.")):
        fora.append({"id": x["id"], "tipo": x["tipo"], "expr": expr, "motivo": "enunciado não elabora na Mathlib d13f23b (módulo não compilou ou nome ausente)"})
        continue
    d0 = rs[0] if rs and rs[0] else None
    if d0 and d0["k"] == "thm":
        fora.append({"id": x["id"], "tipo": x["tipo"], "expr": expr, "motivo": "o nome é um teorema já provado (condicional); a lacuna é a hipótese dele, contada pelo id da hipótese"})
        continue
    full = expr
    for h, r in zip(heads, rs):
        if r is not None and h != r["n"]:
            full = full.replace(h, r["n"])
    imps = sorted({r["m"] for r in rs if r}) or ["Mathlib"]
    if any(not h.startswith("ATK.") for h in heads) and "Mathlib" not in imps:
        imps.append("Mathlib")
    alvos.append({"id": x["id"], "tipo": x["tipo"], "expr": full, "imports": imps,
                  "t": (d0["t"] + " " + full) if d0 else full, "g0": (d0["n"] if d0 else "id")})

# dedupe por expressão
seen, alvos_u = set(), []
for a in alvos:
    if a["expr"] in seen:
        continue
    seen.add(a["expr"])
    alvos_u.append(a)

stream = MB.BitStream()
jobs = []
for a in alvos_u:
    for neg in (False, True):
        g = {"t": ("¬ " if neg else "") + a["t"], "g0": a["g0"]}
        ex = set()
        cm = MB.gerar(g, corpus, K, stream, ex, neg=neg)
        cb = MB.baseline(g, corpus, K, ex)
        jobs.append({"id": f"alvo/{a['id']}/{'neg' if neg else 'pos'}", "conjunto": "alvo", "bloqueio": a["id"],
                     "tipo": a["tipo"], "lado": "refutacao" if neg else "prova",
                     "goal_lean": ("¬ (" + a["expr"] + ")") if neg else a["expr"],
                     "imports": a["imports"], "leak": [], "cands": cm + cb})

# ---------------- calibração: teoremas provados, amostra determinística
thms = [d for d in corpus if d["k"] == "thm" and not d["n"].split(".")[-1].startswith("_") and len(d["t"]) < 600
        and "MotorCand" not in d["n"]]
thms.sort(key=lambda d: hashlib.sha256(d["n"].encode()).hexdigest())
cal = thms[:NCAL]
for d in cal:
    ex = set(by_t[d["t"]])           # o próprio e qualquer declaração de enunciado idêntico
    g = {"t": d["t"], "g0": "id"}
    cm = MB.gerar(g, corpus, K, stream, ex)
    cb = MB.baseline(g, corpus, K, ex)
    jobs.append({"id": f"cal/{d['n']}", "conjunto": "calibracao", "alvo": d["n"], "goal_lean": f"type_of% @{d['n']}",
                 "imports": [d["m"]], "leak": sorted(ex), "cands": cm + cb})

json.dump(jobs, open(sys.argv[6], "w"), ensure_ascii=False, indent=0)
json.dump({"alvos": alvos_u, "fora": fora, "calibracao": [d["n"] for d in cal], "K": K,
           "corpus_declaracoes": len(corpus)}, open(sys.argv[7], "w"), ensure_ascii=False, indent=1)
print(len(alvos_u), "alvos;", len(fora), "fora;", len(cal), "calibração;", len(jobs), "arquivos")
