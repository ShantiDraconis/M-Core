#!/usr/bin/env python3
"""Grafo de declarações G = (V, E) da composição, matriz 7×7 entre problemas, rotas condicionais cruzadas e ciclos.

V: enunciados (chave da composição = texto + definições visíveis), cada um com o problema de origem.
E: uma aresta premissa → conclusão por declaração do Lean (tipo `implicacao` ou `equivalencia`), com
   teorema, repo, ramo e arquivo. Arestas de `↔` aparecem nos dois sentidos e não contam como ciclo.

Regras (decisão do dono do projeto, 21/12/2026):
  * um problema PODE aparecer como hipótese na rota de outro (H ⇒ RH com H de P vs NP, NS, Hodge …): a rota fica
    `condicional_cruzada` e só fecha quando cada hipótese de H fecha por rota que não use a conclusão;
  * circularidade é checada no grafo de DECLARAÇÕES: um ciclo de implicações formado por declarações distintas
    (sem ser o par de uma mesma `↔`) não estabelece nada sozinho e é listado;
  * nada aqui é prova: é leitura textual para o kernel decidir.

Matriz 7×7: célula (i, j) = arestas cuja premissa é de origem i e cuja conclusão é de origem j. Diagonal = interna.
Célula vazia = `a_investigar` (não se afirma transporte nem equivalência).

uso (de atk-kernel/): python3 -I mcnf/grafo.py REPO.git [REPO.git ...] > grafo.json
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import composicao as K  # noqa: E402

LINHAS = K.LINHAS
ORIGEM = [("RH", r"riemann|\bRH\b|/RH|RH\.|zeta|baez|bagchi|nyman|ForaDaLinha|DN\b"),
          ("Beal", r"beal|fermat|\bFLT|darmon"), ("NS", r"navier|stokes|\bNS\b|/NS|enstrof|enstroph|leray"),
          ("PNP", r"p-vs-np|pvsnp|\bPNP\b|/PNP|cook|\bSAT\b|complexity"), ("Hodge", r"hodge|lefschetz"),
          ("BSD", r"\bbsd\b|/BSD|BSD|birch|elliptic|mordell|modularid|gross|kolyvagin"),
          ("YM", r"yang|mills|\bYM\b|/YM|osterwalder")]


def origem(texto):
    for l, pad in ORIGEM:
        if re.search(pad, texto, re.I):
            return l
    return "fundamentos"


def scc(nos, adj):
    """Tarjan iterativo: componentes fortemente conexas."""
    indice, baixo, na_pilha, pilha, comps, i = {}, {}, set(), [], [], 0
    for raiz in nos:
        if raiz in indice:
            continue
        trabalho = [(raiz, iter(adj.get(raiz, ())))]
        indice[raiz] = baixo[raiz] = i
        i += 1
        pilha.append(raiz)
        na_pilha.add(raiz)
        while trabalho:
            v, it = trabalho[-1]
            avancou = False
            for w in it:
                if w not in indice:
                    indice[w] = baixo[w] = i
                    i += 1
                    pilha.append(w)
                    na_pilha.add(w)
                    trabalho.append((w, iter(adj.get(w, ()))))
                    avancou = True
                    break
                if w in na_pilha:
                    baixo[v] = min(baixo[v], indice[w])
            if avancou:
                continue
            trabalho.pop()
            if trabalho:
                baixo[trabalho[-1][0]] = min(baixo[trabalho[-1][0]], baixo[v])
            if baixo[v] == indice[v]:
                c = []
                while True:
                    w = pilha.pop()
                    na_pilha.discard(w)
                    c.append(w)
                    if w == v:
                        break
                if len(c) > 1:
                    comps.append(c)
    return comps


def analisar(repos):
    _, fatos, cru, alvos, regras, _ = K.coletar(repos)
    est = K.ponto_fixo(fatos, regras)
    linha_de = {n: sorted({l for l, _ in s}) for n, s in alvos.items()}
    orig = {}
    for n, reg in fatos.items():
        orig.setdefault(n, linha_de.get(n, [origem(reg["repo"] + " " + reg["arquivo"] + " " + cru.get(n, n))])[0])
    for r in regras:
        o = origem(r["reg"]["repo"] + " " + r["reg"]["arquivo"])
        for n in (r["conclusao"], *r["premissas"]):
            orig.setdefault(n, linha_de.get(n, [origem(cru.get(n, n))] if origem(cru.get(n, n)) != "fundamentos" else [o])[0])
    # todas as arestas, cada uma com a declaração que a produz
    def decl(r):
        return (r["reg"]["teorema"], r["reg"]["repo"], r["reg"]["ramo"], r["reg"]["arquivo"])

    adj, por_aresta = {}, {}
    for r in regras:
        for p in r["premissas"]:
            adj.setdefault(p, set()).add(r["conclusao"])
            por_aresta.setdefault((p, r["conclusao"]), set()).add(decl(r))
    comps = []
    for c in scc(list(adj), adj):
        if len(c) == 2:
            a, b = c
            # só o par de uma mesma ↔ (inclusive condicional, H → (A ↔ B)) não é ciclo de declarações distintas
            if por_aresta.get((a, b), set()) == por_aresta.get((b, a), set()) and len(por_aresta.get((a, b), ())) == 1:
                continue
        comps.append(c)

    def ancorado(cs):
        """o componente recebe derivação estabelecida de fora (fato, ou regra com todas as premissas fora)?"""
        for n in cs:
            e = est.get(n)
            if not e:
                continue
            if "fato" in e or not any(p in cs for p in regras[e["regra"]]["premissas"]):
                return True
        return False

    ciclos = []
    for c in sorted(comps, key=len, reverse=True)[:25]:
        cs = set(c)
        ds = sorted({decl(r) for r in regras if r["conclusao"] in cs and any(p in cs for p in r["premissas"])})
        ciclos.append({"tamanho": len(c), "enunciados": [cru.get(n, n)[:140] for n in c[:8]],
                       "origens": sorted({orig.get(n, "fundamentos") for n in c}),
                       "declaracoes_distintas": len(ds), "estabelecido_fora_do_ciclo": ancorado(cs),
                       "declaracoes": [{"teorema": t, "repo": rp.removesuffix(".git"), "ramo": rm, "arquivo": a}
                                       for t, rp, rm, a in ds[:8]]})
    sem_conclusao = {}

    def estabelecidos_sem(conc):
        """ponto fixo sem a própria conclusão: uma hipótese só conta se fecha por rota que não use `conc`."""
        if conc not in sem_conclusao:
            sem_conclusao[conc] = K.ponto_fixo({n: v for n, v in fatos.items() if n != conc},
                                               [r for r in regras if r["conclusao"] != conc
                                                and conc not in r["premissas"]])
        return sem_conclusao[conc]

    nomes = list(LINHAS) + ["fundamentos"]
    matriz = {i: {j: {"arestas": 0, "exemplos": []} for j in nomes} for i in nomes}
    cruzadas = {l: [] for l in LINHAS}
    for r in regras:
        oc = orig.get(r["conclusao"], "fundamentos")
        for p in r["premissas"]:
            op = orig.get(p, "fundamentos")
            cel = matriz[op][oc]
            cel["arestas"] += 1
            if len(cel["exemplos"]) < 3:
                cel["exemplos"].append({"teorema": r["reg"]["teorema"], "repo": r["reg"]["repo"].removesuffix(".git"),
                                        "ramo": r["reg"]["ramo"], "arquivo": r["reg"]["arquivo"], "tipo": r["tipo"]})
        alvo_linhas = linha_de.get(r["conclusao"], [])
        for l in alvo_linhas:
            outras = sorted({ol for p in r["premissas"] for ol in linha_de.get(p, []) if ol != l})
            if not outras:
                continue
            est_sem = estabelecidos_sem(r["conclusao"])
            abertas = [cru.get(p, p) for p in r["premissas"] if p not in est_sem]
            cruzadas[l].append({"teorema": r["reg"]["teorema"], "repo": r["reg"]["repo"].removesuffix(".git"),
                                "ramo": r["reg"]["ramo"], "arquivo": r["reg"]["arquivo"], "tipo": r["tipo"],
                                "conclusao": cru.get(r["conclusao"], r["conclusao"])[:140],
                                "hipoteses_de_outras_linhas": outras,
                                "premissas": [cru.get(p, p)[:140] for p in r["premissas"]],
                                "premissas_abertas": abertas[:6],
                                "estado": "PROOF_REQUIRED" if abertas else "VERIFICATION_REQUIRED",
                                "fecha_quando": "cada hipótese de outra linha fechar por rota que não use " + l})
    for l in cruzadas:
        vistos, ded = set(), []
        for x in cruzadas[l]:
            k = (x["conclusao"], tuple(x["premissas"]))
            if k not in vistos:
                vistos.add(k)
                ded.append(x)
        cruzadas[l] = ded
    for i in nomes:
        for j in nomes:
            if matriz[i][j]["arestas"] == 0:
                matriz[i][j]["estado"] = "a_investigar"
            else:
                matriz[i][j]["estado"] = "formalizado_textual_nao_verificado"
    return {
        "V": len(set(orig) | set(est)), "E": sum(len(r["premissas"]) for r in regras),
        "declaracoes": len(regras) + len(fatos),
        "arestas_por_tipo": {t: sum(1 for r in regras if r["tipo"] == t) for t in ("implicacao", "equivalencia")},
        "vertices_por_origem": {o: sum(1 for v in orig.values() if v == o) for o in nomes},
        "matriz_7x7": matriz,
        "rotas_condicionais_cruzadas": {l: {"total": len(v), "rotas": v[:15]} for l, v in cruzadas.items()},
        "ciclos_de_declaracoes": {"componentes": len(comps), "maiores": ciclos},
        "escopo": "leitura textual da ponta de cada ramo; arestas são candidatas para o kernel, não certificados",
        "certificado_emitido": False,
    }


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print(__doc__)
        sys.exit(1)
    print(json.dumps(analisar(sys.argv[1:]), ensure_ascii=False, indent=1))
