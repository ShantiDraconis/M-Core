#!/usr/bin/env python3
"""Arquitetura de 21 agentes (A01–A21) como REGISTRO + FILA com cache, não 21 workflows.

Nenhum agente prova ou declara matemática; só o kernel (lake build + TSV) faz isso. Cada agente tem
missão, entradas e uma execução determinística quando existe uma; as demais ficam `proposta`
(sem execução, registrado) até haver Lean/matemática nova. Cache por hash das entradas: sem mudança, não reexecuta.
Uso (de atk-kernel/):  python3 -I mcnf/agentes21.py
Escreve apenas mcnf/equipe21/.
"""
import hashlib, importlib.util, json, os, shutil, sys
from fractions import Fraction
AQUI = os.path.dirname(os.path.abspath(__file__)); RAIZ = os.path.dirname(AQUI); OUT = os.path.join(AQUI, "equipe21")
os.makedirs(OUT, exist_ok=True)

def mod(a):
    sp = importlib.util.spec_from_file_location(a[:-3], os.path.join(AQUI, a)); m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m); return m
J = mod("julgar.py")
def ler(p): return json.load(open(os.path.join(AQUI, p), encoding="utf-8"))
def h(*ps):
    d = hashlib.sha256()
    for p in ps:
        q = p if os.path.isabs(p) else os.path.join(RAIZ, p)
        d.update(open(q, "rb").read() if os.path.exists(q) else b"-")
    return d.hexdigest()[:16]
LEAN = bool(shutil.which("lake"))
G = json.load(open(os.path.join(RAIZ, "scripts/terminal_gates.json"), encoding="utf-8"))["lines"]
ID = {l["id"]: l for l in G}

def frente(linha, missao):
    def run():
        l = ID[linha]; rel = {x["linha"]: x for x in ler("relatorio_agente.json")["linhas"]}[linha]
        return {"missao": missao, "produtor": l["producer"], "falta": rel["distancia"], "declaracao": rel["declaracao"],
                "execucao": "frente de ataque: não prova; o estado vem do kernel"}
    return run

def a10():
    # limites direcionais verificados em aritmética exata (ex.: x/(x+y) em trajetórias y=cx)
    r = {str(c): {str(x): str(Fraction(x) / (Fraction(x) + c * Fraction(x))) for x in (Fraction(1, 10), Fraction(1, 1000))} for c in (0, 1, 2)}
    return {"trajetorias_y=cx": r, "nota": "valor depende de c: sem limite bilateral em (0,0) (ver MCoreClosure.trajetorias_distintas, não compilado)"}

def a16():
    g = J.grafo_imports(RAIZ); cones = {}
    def cone(m, vis=None):
        vis = vis if vis is not None else set()
        for v in g.get(m, []):
            if v not in vis: vis.add(v); cone(v, vis)
        return vis
    for l in G:
        eq = (l.get("producer_equivalence") or "").rsplit(".", 1)[0]
        raiz = eq if eq in g else None
        cones[l["id"]] = cone(raiz) | {raiz} if raiz else set()
    pares = {}
    ids = [i for i in cones if cones[i]]
    for i in range(len(ids)):
        for j in range(i + 1, len(ids)):
            c = cones[ids[i]] & cones[ids[j]]
            if c: pares[f"{ids[i]}~{ids[j]}"] = len(c)
    return {"linhas_com_cone": {k: len(v) for k, v in cones.items() if v}, "modulos_compartilhados": pares,
            "nota": "compartilhar imports não é relação matemática entre produtores; é só candidato a conexão"}

def a18():
    # Q_{2,4}(1,λ) com λ_2=-1, em racionais exatos (confere o valor 13/60 do rascunho Lean)
    w = lambda j: Fraction(1, j * (j + 1))
    q = sum(w(j) * (1 - (j % 2)) ** 2 for j in range(1, 5))
    return {"Q_2_4": str(q), "esperado": "13/60", "confere": q == Fraction(13, 60)}

def a19(): return {"lake": LEAN, "compilacao": "não foi possível rodar o kernel" if not LEAN else "executar `lake build` fora desta fila"}
def a20(): return {"veredito_juiz": json.load(open(os.path.join(AQUI, "veredito_juiz.json"), encoding="utf-8"))["juiz"]}
def a21():
    r = ler("relatorio_agente.json"); return {"CLOSED_MATH": r["CLOSED_MATH"], "FINAL_ROOT": r["FINAL_ROOT"],
        "linhas": {l["linha"]: l["declaracao"] for l in r["linhas"]}}
def a15():
    try: return json.load(open(os.path.join(AQUI, "equipe", "mineracao_existente.json"), encoding="utf-8"))
    except OSError: return {"nota": "rode agentes_equipe.py antes"}
def proposta(m): return lambda: {"missao": m, "execucao": "proposta: sem execução determinística; exige matemática nova ou Lean"}

AGENTES = [
 ("A01", "Riemann", "Determinar o limite residual", frente("RH", "Determinar o limite residual"), ["relatorio_agente.json"]),
 ("A02", "Beal", "Eliminar as famílias primitivas restantes", frente("Beal", "Eliminar as famílias primitivas restantes"), ["relatorio_agente.json"]),
 ("A03", "Navier–Stokes", "Demonstrar o controle global da enstrofia", frente("NS", "Demonstrar o controle global da enstrofia"), ["relatorio_agente.json"]),
 ("A04", "P vs NP", "Construir a testemunha universal de falha", frente("PNP", "Construir a testemunha universal de falha"), ["relatorio_agente.json"]),
 ("A05", "Hodge", "Produzir ciclos algébricos realizadores", frente("Hodge", "Produzir ciclos algébricos realizadores"), ["relatorio_agente.json"]),
 ("A06", "BSD", "Identificar postos e coeficiente líder", frente("BSD", "Identificar postos e coeficiente líder"), ["relatorio_agente.json"]),
 ("A07", "Yang–Mills", "Construir o gap físico uniforme", frente("YM", "Construir o gap físico uniforme"), ["relatorio_agente.json"]),
 ("A08", "FALTA", "Recuperação exata de parâmetros ausentes", proposta("Recuperação exata de parâmetros ausentes"), []),
 ("A09", "NULL", "Informação ausente e restrições admissíveis", proposta("Informação ausente e restrições admissíveis"), []),
 ("A10", "INDETERMINATE", "Limites, direções e singularidades", a10, []),
 ("A11", "ETC", "Continuação de sequências e leis universais", proposta("Continuação de sequências e leis universais"), []),
 ("A12", "SCALE", "Infinitesimais, infinito, π, Fibonacci e Planck", proposta("Infinitesimais, infinito, π, Fibonacci e Planck"), []),
 ("A13", "OPERATOR", "Operações, valorações e composição", proposta("Operações, valorações e composição"), []),
 ("A14", "ELIMINATION", "Eliminação de incógnitas e dependências correlacionadas", proposta("Eliminação de incógnitas e dependências correlacionadas"), []),
 ("A15", "MINER", "Minerar demonstrações nas branches", a15, ["mcnf/equipe/mineracao_existente.json"]),
 ("A16", "CONNECTOR", "Conectar produtores de problemas distintos", a16, ["scripts/terminal_gates.json"]),
 ("A17", "ANALYTIC", "Desenvolver demonstrações analíticas", proposta("Desenvolver demonstrações analíticas"), []),
 ("A18", "EXACT", "Aritmética racional e intervalar", a18, []),
 ("A19", "LEAN", "Formalização e compilação", a19, []),
 ("A20", "FIDELITY", "Fidelidade, axiomas e não circularidade", a20, ["mcnf/veredito_juiz.json"]),
 ("A21", "ROOT", "Integrar certificados e calcular FINAL_ROOT", a21, ["relatorio_agente.json"]),
]

def main():
    for a in ("agente_provador.py", "agente_mcnf.py", "agente_juiz.py", "agentes_equipe.py"):
        os.system(f'{sys.executable} -I {os.path.join(AQUI, a)} >/dev/null 2>&1')
    cp = os.path.join(OUT, "cache.json")
    cache = json.load(open(cp, encoding="utf-8")) if os.path.exists(cp) else {}
    res, exec_, hit = {}, 0, 0
    for aid, nome, missao, fn, ent in AGENTES:
        k = aid + ":" + h(*[os.path.join("mcnf", e) if not e.startswith(("mcnf/", "scripts/")) else e for e in ent], "mcnf/agentes21.py")
        if k in cache and aid not in ("A10", "A16", "A18", "A19", "A21"): res[aid] = cache[k]; hit += 1; continue
        res[aid] = {"nome": nome, "missao": missao, "resultado": fn()}; cache[k] = res[aid]; exec_ += 1
    json.dump(cache, open(cp, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    exe = sum(1 for a in AGENTES if "proposta" not in str(res[a[0]]["resultado"].get("execucao", "")))
    out = {"agentes": res, "executados": exec_, "cache": hit, "com_execucao_deterministica": exe, "apenas_propostos": 21 - exe,
           "aviso": "nenhuma quantidade de agentes fecha uma conjectura; autoridade = kernel"}
    json.dump(out, open(os.path.join(OUT, "resultado.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(f"21 agentes: {exe} com execução determinística, {21-exe} apenas propostos; executados={exec_} cache={hit}")
    print("A18:", res["A18"]["resultado"]); print("A16:", res["A16"]["resultado"]); print("A21:", res["A21"]["resultado"])
if __name__ == "__main__":
    sys.exit(main())
