#!/usr/bin/env python3
"""Executa o delta do kernel por lotes (gate/delta_lotes.json), cada lote uma etapa completa:
checar (pin, já feito, dependências) → compilar (lake build) → auditar (lake env lean: #print axioms do próprio
arquivo) → gravar (uma linha DELTA_RESULT por módulo, assim que termina) → listar correções (DELTA_LOTE_RESULT).

Nada se perde num corte: cada módulo é gravado ao terminar, no log e em $OUT/delta.jsonl, e cada lote fecha com
o seu resumo. registrar_delta.py transforma essas linhas em registro/KERNEL_DELTA.json (checkpoint por commit).

- já feito: módulo com resultado em ../registro/KERNEL_DELTA.json para o mesmo sha256 é pulado (JA_REGISTRADO);
- dependência do delta que falhou ou foi bloqueada → BLOQUEADO_POR_DEPENDENCIA, sem build; os independentes seguem;
- teto de custo: estimativa = minutos decorridos × GATE_USD_MIN (padrão 0,00926 = 8 vCPU a US$ 20/mês e 24 GB a
  US$ 10/mês por GB, em uso pleno, 30 dias). Antes de cada módulo: teto total GATE_USD_TOTAL (padrão 2) para tudo
  (DELTA_PARADO); teto por lote GATE_USD_LOTE (padrão 0,40) encerra o lote (NAO_EXECUTADO_TETO_LOTE) e passa ao seguinte;
- GATE_LOTES escolhe os lotes ("3", "2-4", "1,5"); padrão: todos.

uso (de atk-kernel/, dentro de run_targets.sh): python3 -I gate/delta_lotes.py OUT
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import time

OUT = sys.argv[1]
LAKE = os.environ.get("GATE_LAKE", "lake")
USD_MIN = float(os.environ.get("GATE_USD_MIN", "0.00926"))
TETO_TOTAL = float(os.environ.get("GATE_USD_TOTAL", "2"))
TETO_LOTE = float(os.environ.get("GATE_USD_LOTE", "0.40"))
# Commits cujas entradas do registro valem para pular (prefixos, separados por vírgula). Vazio: qualquer commit.
# Um módulo cujo fecho de imports mudou volta ao delta com o mesmo sha256 do arquivo; sem esta lista ele seria
# pulado como JA_REGISTRADO sem ter sido compilado sobre o fecho novo.
VALIDOS = [c.strip() for c in os.environ.get("GATE_REGISTRO_VALIDO", "").split(",") if c.strip()]


def vale(r):
    return not VALIDOS or any(str(r.get("commit_fonte", "")).startswith(c) for c in VALIDOS)
INICIO = float(os.environ.get("GATE_INICIO", time.time()))  # início do serviço (prepare incluído)
PADRAO = {"propext", "Classical.choice", "Quot.sound"}


def custo(desde=INICIO):
    return round((time.time() - desde) / 60 * USD_MIN, 4)


def escolhidos(spec, n):
    if not spec:
        return list(range(1, n + 1))
    r = set()
    for parte in spec.split(","):
        a, _, b = parte.partition("-")
        r.update(range(int(a), int(b or a) + 1))
    return sorted(x for x in r if 1 <= x <= n)


def emitir(tipo, d):
    linha = tipo + " " + json.dumps(d, ensure_ascii=False)
    print(linha, flush=True)
    with open(os.path.join(OUT, "delta.jsonl"), "a", encoding="utf-8") as f:
        f.write(linha + "\n")
        f.flush()
        os.fsync(f.fileno())


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest() if os.path.exists(p) else "ausente"


def ler(p):
    return open(p, encoding="utf-8", errors="replace").read() if os.path.exists(p) else ""


def rodar(cmd, log):
    with open(log, "w") as f:
        return subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT).returncode


def restantes(plano, lotes, k, m):
    """Módulos ainda não executados nesta rodada, na ordem dos lotes, a partir de m no lote k."""
    out, achou = [], False
    for lote in plano["lotes"]:
        if lote["lote"] not in lotes or lote["lote"] < k:
            continue
        for x in lote["modulos"]:
            achou = achou or (lote["lote"] == k and x["modulo"] == m) or lote["lote"] > k
            if achou:
                out.append(x["modulo"])
    return out


def main():
    plano = json.load(open("gate/delta_lotes.json", encoding="utf-8"))
    reg_p = os.path.join("..", "registro", "KERNEL_DELTA.json")
    feito = {}
    if os.path.exists(reg_p):
        for m, r in json.load(open(reg_p, encoding="utf-8")).get("modulos", {}).items():
            feito[m] = r
    ruins, total = set(), 0
    arq = {x["modulo"]: x["arquivo"][len("atk-kernel/"):] for l in plano["lotes"] for x in l["modulos"]}
    for m, r in feito.items():  # falha já registrada para a mesma fonte bloqueia os dependentes, em qualquer lote
        if r.get("estado") == "FALHOU" and m in arq and r.get("sha256") == sha(arq[m]) and vale(r):
            ruins.add(m)
    lotes = escolhidos(os.environ.get("GATE_LOTES", ""), len(plano["lotes"]))
    for lote in plano["lotes"]:
        k = lote["lote"]
        if k not in lotes:
            continue
        t0, res = time.time(), {}
        emitir("DELTA_LOTE_START", {"lote": k, "modulos": lote["n_modulos"], "custo_ate_agora_usd": custo()})
        parar_lote = False
        for x in lote["modulos"]:
            m, f = x["modulo"], x["arquivo"][len("atk-kernel/"):]
            base = {"lote": k, "modulo": m, "arquivo": x["arquivo"], "sha256": sha(f)}
            r0 = feito.get(m)
            if r0 and r0.get("sha256") == base["sha256"] and r0.get("estado") in ("COMPILADO", "FALHOU") and vale(r0):
                res[m] = r0["estado"]
                if r0["estado"] != "COMPILADO":
                    ruins.add(m)
                emitir("DELTA_RESULT", dict(base, estado="JA_REGISTRADO", anterior=r0["estado"]))
                continue
            if custo() >= TETO_TOTAL:
                emitir("DELTA_PARADO", {"motivo": "teto_total", "custo_estimado_usd": custo(), "lote": k, "proximo": m,
                                        "restantes": restantes(plano, lotes, k, m)})
                return 2
            if parar_lote or custo(t0) >= TETO_LOTE:
                parar_lote = True
                res[m] = "NAO_EXECUTADO_TETO_LOTE"
                emitir("DELTA_RESULT", dict(base, estado=res[m]))
                continue
            bloq = [d for d in x["depende_no_delta"] if d in ruins]
            if bloq:
                ruins.add(m)
                res[m] = "BLOQUEADO_POR_DEPENDENCIA"
                emitir("DELTA_RESULT", dict(base, estado=res[m], dependencias_com_falha=bloq))
                continue
            if subprocess.run(["sha256sum", "--quiet", "-c", "gate/PIN.sha256"]).returncode != 0:
                emitir("DELTA_PARADO", {"motivo": "pin_mudou", "lote": k, "proximo": m,
                                        "restantes": restantes(plano, lotes, k, m)})
                return 3
            tag = m.replace(".", "_")
            t1 = time.time()
            rcb = rodar([LAKE, "build", m], os.path.join(OUT, tag + ".build"))
            rca = rodar([LAKE, "env", "lean", f], os.path.join(OUT, tag + ".audit")) if rcb == 0 else 1
            erros = [l for l in ler(os.path.join(OUT, tag + ".build")).splitlines() if re.search(r"(?:^|\s)error: \S+:\d+:\d+|:\d+:\d+: error", l)][:20]
            if rcb != 0 and not erros:
                erros = [l for l in ler(os.path.join(OUT, tag + ".build")).splitlines() if l.strip()][-20:]
            axs = {}
            for l in ler(os.path.join(OUT, tag + ".audit")).splitlines():
                mm = re.match(r"'(\S+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", l)
                if mm:
                    axs[mm.group(1)] = [a.strip() for a in (mm.group(2) or "").split(",") if a.strip()]
            estado = "COMPILADO" if rcb == 0 else "FALHOU"
            if estado != "COMPILADO":
                ruins.add(m)
            res[m] = estado
            total += 1
            emitir("DELTA_RESULT", dict(base, estado=estado, compilou=rcb == 0, auditoria_ok=rca == 0, erros=erros,
                                        axiomas=axs, todos_padrao=bool(axs) and all(set(v) <= PADRAO for v in axs.values()),
                                        sem_print_axioms=rcb == 0 and not axs, segundos=round(time.time() - t1)))
        cont = {}
        for e in res.values():
            cont[e] = cont.get(e, 0) + 1
        emitir("DELTA_LOTE_RESULT", {
            "lote": k, "contagem": cont, "custo_lote_usd": custo(t0), "custo_total_usd": custo(),
            "corrigir_antes_do_proximo": sorted(m for m, e in res.items() if e == "FALHOU"),
            "bloqueados": sorted(m for m, e in res.items() if e == "BLOQUEADO_POR_DEPENDENCIA"),
            "nao_executados": sorted(m for m, e in res.items() if e == "NAO_EXECUTADO_TETO_LOTE")})
    emitir("DELTA_DONE", {"lotes": lotes, "compilacoes": total, "custo_total_usd": custo()})
    return 0


if __name__ == "__main__":
    sys.exit(main())
