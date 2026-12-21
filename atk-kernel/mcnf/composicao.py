#!/usr/bin/env python3
"""Composição total das rotas (Shanti Draconis, comando `fechamento`).

Encadeia TODAS as implicações de todas as branches até o ponto fixo: um enunciado conta como
estabelecido se há um teorema sem argumentos com esse enunciado ou se ele é a conclusão de uma
implicação cujas premissas já estão todas estabelecidas. Para cada linha responde:
  * existe cadeia que chega a um alvo (fechamento exato)? qual é a árvore inteira?
  * a cadeia usa prova externa (`import Main`, integração externa)?
  * se não fecha: quais premissas exatas faltam nas melhores rotas, depois da composição completa,
    e como cada premissa aberta se decompõe um nível abaixo.
Também procura `False` estabelecido (inconsistência no conjunto de fontes).

Leitura TEXTUAL, como nos.py: mesma exclusão de arquivos com sorry/admit/axiom/native_decide.
Implicações com variáveis ligadas no enunciado (esquemas) ficam de fora: casar texto com variáveis
livres entre arquivos diferentes não é dedução. Todo resultado é candidato para o kernel, nunca
certificado.

Uso (de atk-kernel/): python3 -I mcnf/composicao.py REPO.git [REPO.git ...]
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import closure as C  # noqa: E402
import nos as N  # noqa: E402

LINHAS = ("RH", "Beal", "NS", "PNP", "Hodge", "BSD", "YM")
LOCAL = re.compile(r"[a-z_]\w*")
# imports de provas externas: grh-lean (`Main`), anthropics/fermats-last-theorem (`Theorems.*`, `FLT*`)
EXTERNO = re.compile(r"^import\s+(?:Main|Theorems\.|FLT|GRH)\b", re.M)


def variaveis(binders):
    nomes = set()
    for g in re.findall(r"[({\[⦃]\s*([^:(){}\[\]⦃⦄]+?)\s*:", binders):
        nomes.update(x for x in g.split() if re.fullmatch(r"[^\W\d]\w*'*", x))
    return nomes


def tem_livre(texto, nomes):
    return bool(nomes) and any(t in nomes for t in re.findall(r"[^\W\d][\w']*", texto))


def externo(reg):
    return reg["importa_prova_externa"] or (reg["repo"].startswith("clay-riemann-proof")
                                            and reg["arquivo"].startswith("integration/"))


SUJO = re.compile(r"\bsorry\b|\badmit\b|^\s*(?:private\s+|protected\s+)?axiom\s|native_decide|implemented_by|"
                  r"@\[\s*extern|\bunsafe\b", re.M)
# Hipóteses que não aparecem no enunciado: `include h` e `variable [Fact P]` entram em todo teorema da seção.
OCULTA = re.compile(r"^\s*include\s|^\s*variable\b[^\n]*\[\s*(?:\w+\s*:\s*)?Fact\b", re.M)
IMPORT = re.compile(r"^import\s+([\w.«»']+)", re.M)


def contaminados(textos, todos):
    """sha -> True se, em TODOS os ramos onde aparece, o arquivo é sujo ou importa (transitivamente,
    no mesmo ramo) um arquivo sujo. Import resolvido por sufixo de caminho (A.B.C -> .../A/B/C.lean)."""
    limpo = {sha: C.sem_comentarios(t) for sha, t in textos.items()}
    sujo = {sha: bool(SUJO.search(t)) for sha, t in limpo.items()}
    imps = {sha: [m.replace(".", "/") + ".lean" for m in IMPORT.findall(t)] for sha, t in limpo.items()}
    ruim = {}
    for (repo, ramo), mapa in N.RAMOS.items():
        sufixos = {}
        for caminho, sha in mapa.items():
            partes = caminho.split("/")
            for i in range(len(partes)):
                sufixos.setdefault("/".join(partes[i:]), []).append(sha)
        memo = {}

        def visita(sha, pilha=()):
            if sha in memo:
                return memo[sha]
            if sha in pilha or sha not in sujo:
                return False
            r = sujo[sha] or any(visita(d, pilha + (sha,)) for alvo in imps[sha] for d in sufixos.get(alvo, []))
            memo[sha] = r
            return r

        for sha in set(mapa.values()):
            ruim.setdefault(sha, []).append(visita(sha))
    return {sha: all(v) for sha, v in ruim.items()}


ESTATISTICA = {}


def coletar(repos):
    textos, onde, todos = N.fontes(repos)
    com_axiomas = {N.projeto(*loc) for sha, txt in textos.items()
                   if re.search(r"^\s*axiom\s", C.sem_comentarios(txt), re.M) for loc in todos[sha]} - {None}
    ruim = contaminados(textos, todos)
    ESTATISTICA.update(arquivos_sujos_ou_que_importam_sujos=sum(ruim.values()), arquivos_com_hipotese_oculta=0)
    fatos, cru, alvos, regras, esquemas = {}, {}, {}, [], 0
    for sha, txt in textos.items():
        if any(N.projeto(*loc) in com_axiomas for loc in todos[sha]):
            continue
        s = C.sem_comentarios(txt)
        if SUJO.search(s) or ruim.get(sha, False):
            continue
        if OCULTA.search(s):
            ESTATISTICA["arquivos_com_hipotese_oculta"] += 1
            continue
        ext = bool(EXTERNO.search(s))
        for m in C.DECL.finditer(s):
            a = C.assinatura(s, m.end())
            if not a:
                continue
            b, tipo = a[0], " ".join(a[1].split())
            reg = {"teorema": m.group(1), "repo": onde[sha][0], "ramo": onde[sha][1], "arquivo": onde[sha][2],
                   "importa_prova_externa": ext}

            def anota(raw):
                n = N.norm(raw)
                cru.setdefault(n, raw)
                al = C.alvo_direto(raw)
                if al:
                    alvos.setdefault(n, set()).add((al[1], al[0]))
                return n

            if not b.strip() and not any(c in tipo for c in "→↔"):
                n = anota(tipo)
                if n and not LOCAL.fullmatch(n) and (n not in fatos or externo(fatos[n]) > externo(reg)):
                    fatos[n] = reg
                continue
            if tipo.startswith(("∀", "∃")):
                continue
            livres = variaveis(b)
            lados = N.topo(tipo, "↔")
            pares = [([lados[0]], lados[1]), ([lados[1]], lados[0])] if len(lados) == 2 else \
                [(N.topo(tipo, "→")[:-1], N.topo(tipo, "→")[-1])]
            for ante, concl in pares:
                hips = N.premissas_dos_binders(b) + [x for x in ante if x]
                if not hips or not concl:
                    continue
                if tem_livre(concl, livres) or any(tem_livre(h, livres) for h in hips):
                    esquemas += 1
                    continue
                cn = anota(concl)
                pn = tuple(dict.fromkeys(anota(h) for h in hips))
                if not cn or cn in pn or LOCAL.fullmatch(cn) or any(LOCAL.fullmatch(p) for p in pn):
                    continue
                regras.append({"premissas": pn, "conclusao": cn, "reg": reg})
    return len(textos), fatos, cru, alvos, regras, esquemas


def ponto_fixo(fatos, regras):
    # fase 1: fecho por encadeamento para frente (cada enunciado entra uma vez)
    est = {n: {"fato": reg} for n, reg in fatos.items()}
    falta = [sum(p not in est for p in r["premissas"]) for r in regras]
    por_premissa = {}
    for i, r in enumerate(regras):
        for p in r["premissas"]:
            por_premissa.setdefault(p, []).append(i)
    fila = []
    for i, r in enumerate(regras):
        if falta[i] == 0 and r["conclusao"] not in est:
            est[r["conclusao"]] = {"regra": i}
            fila.append(r["conclusao"])
    while fila:
        n = fila.pop()
        for i in por_premissa.get(n, []):
            falta[i] -= 1
            if falta[i] == 0 and regras[i]["conclusao"] not in est:
                est[regras[i]["conclusao"]] = {"regra": i}
                fila.append(regras[i]["conclusao"])
    # fase 2: preferir derivações sem prova externa (True -> False, monótono)
    ext = {n: (externo(e["fato"]) if "fato" in e else True) for n, e in est.items()}
    prontas = [i for i, r in enumerate(regras) if all(p in est for p in r["premissas"])]
    mudou = True
    while mudou:
        mudou = False
        for i in prontas:
            r = regras[i]
            c = r["conclusao"]
            if ext[c] and not externo(r["reg"]) and not any(ext[p] for p in r["premissas"]):
                ext[c] = False
                est[c] = {"regra": i}
                mudou = True
    for n in est:
        est[n]["externa"] = ext[n]
    return est


def arvore(n, est, regras, cru, vistos, prof=0):
    if n in vistos or prof > 40:
        return {"enunciado": cru.get(n, n), "ver_acima": True}
    vistos.add(n)
    e = est[n]
    if "fato" in e:
        f = e["fato"]
        return {"enunciado": cru.get(n, n), "por": {k: f[k] for k in ("teorema", "repo", "ramo", "arquivo")},
                "tipo": "teorema sem hipóteses", "externa": e["externa"]}
    r = regras[e["regra"]]
    return {"enunciado": cru.get(n, n), "por": {k: r["reg"][k] for k in ("teorema", "repo", "ramo", "arquivo")},
            "tipo": "implicação", "externa": e["externa"],
            "premissas": [arvore(p, est, regras, cru, vistos, prof + 1) for p in r["premissas"]]}


def folhas(no):
    """Teoremas sem hipóteses na base de uma árvore de derivação (o que o kernel precisa conferir)."""
    if no.get("ver_acima"):
        return []
    if "premissas" not in no:
        return [no["por"]]
    return [f for p in no["premissas"] for f in folhas(p)]


def analisar(repos):
    arquivos, fatos, cru, alvos, regras, esquemas = coletar(repos)
    est = ponto_fixo(fatos, regras)
    por_conclusao = {}
    for i, r in enumerate(regras):
        por_conclusao.setdefault(r["conclusao"], []).append(i)

    def rotas_para(n, k=3):
        out = []
        for i in por_conclusao.get(n, []):
            r = regras[i]
            abertas = [p for p in r["premissas"] if p not in est]
            out.append({"teorema": r["reg"]["teorema"], "arquivo": r["reg"]["arquivo"], "ramo": r["reg"]["ramo"],
                        "abertas": [cru.get(p, p) for p in abertas], "n_abertas": len(abertas)})
        out.sort(key=lambda x: (x["n_abertas"], x["teorema"]))
        return out[:k]

    falso = [n for n in ("False", "false = true") if n in est]
    resultado = {}
    for linha in LINHAS:
        nos_alvo = [n for n, s in alvos.items() if any(l == linha for l, _ in s)]
        # A linha só fecha quando o ENUNCIADO dela está estabelecido. Uma ponte, um produtor ou
        # uma ligação estabelecidos (ex.: FermatLastTheorem = B2 de Beal) são peças, não fechamento.
        enunciados = [n for n in nos_alvo if any(l == linha and p == "enunciado" for l, p in alvos[n])]
        fechados = [n for n in enunciados if n in est]
        pecas = [n for n in nos_alvo if n in est and n not in enunciados]
        sem_ext = [n for n in fechados if not est[n]["externa"]]
        melhores = []
        for n in nos_alvo:
            for i in por_conclusao.get(n, []):
                r = regras[i]
                abertas = [p for p in r["premissas"] if p not in est]
                if not abertas:
                    continue
                melhores.append({"alvo": cru.get(n, n), "papel": sorted(p for l, p in alvos[n] if l == linha),
                                 "teorema": r["reg"]["teorema"], "arquivo": r["reg"]["arquivo"], "ramo": r["reg"]["ramo"],
                                 "repo": r["reg"]["repo"], "n_abertas": len(abertas),
                                 "abertas": [{"premissa": cru.get(p, p), "decomposicao": rotas_para(p)} for p in abertas]})
        melhores.sort(key=lambda x: (x["n_abertas"], x["teorema"], x["arquivo"]))
        dedup, vistos = [], set()
        for x in melhores:
            chave = (x["alvo"], tuple(a["premissa"] for a in x["abertas"]))
            if chave not in vistos:
                vistos.add(chave)
                dedup.append(x)
        abertas_freq = {}
        for x in melhores:
            for a in x["abertas"]:
                abertas_freq[a["premissa"]] = abertas_freq.get(a["premissa"], 0) + 1
        resultado[linha] = {
            "alvos_textuais": len(nos_alvo),
            # MCORE_SEM_PROVA_EXTERNA=1: prova externa (fora do ShantiDraconis) não fecha linha; fica como peça.
            # Com False estabelecido, todo fechamento é vácuo: nenhuma linha fecha até a inconsistência sair.
            "fecha": (not falso) and (bool(sem_ext) if os.environ.get("MCORE_SEM_PROVA_EXTERNA") == "1" else bool(fechados)),
            "fecha_vacuo_por_False": bool(falso) and bool(fechados),
            "folhas": sorted({f"{x['teorema']}@{x['repo']}:{x['ramo']}:{x['arquivo']}" for n in (sem_ext or fechados)[:3]
                              for x in folhas(arvore(n, est, regras, cru, set()))})[:12],
            "fecha_com_prova_externa": bool(fechados), "fecha_sem_prova_externa": bool(sem_ext),
            "cadeias": [arvore(n, est, regras, cru, set()) for n in (sem_ext or fechados)[:3]],
            "pecas_estabelecidas": [{"alvo": cru.get(n, n), "papel": sorted(p for l, p in alvos[n] if l == linha),
                                     "externa": est[n]["externa"]} for n in pecas],
            "rotas_restantes": len(dedup),
            "melhores_rotas": dedup[:8],
            "premissas_abertas_mais_frequentes": sorted(abertas_freq.items(), key=lambda kv: -kv[1])[:12],
        }
    return {
        "arquivos": arquivos, "teoremas_sem_hipoteses": len(fatos), "implicacoes": len(regras),
        "esquemas_descartados": esquemas,
        "estabelecidos": len(est), "estabelecidos_por_composicao": sum(1 for e in est.values() if "regra" in e),
        "inconsistencia": {"False_estabelecido": bool(falso),
                           "cadeia": arvore(falso[0], est, regras, cru, set()) if falso else None,
                           "folhas": sorted({f"{x['teorema']}@{x['repo']}:{x['ramo']}:{x['arquivo']}"
                                             for x in folhas(arvore(falso[0], est, regras, cru, set()))})[:20] if falso else []},
        "filtros": dict(ESTATISTICA),
        "por_linha": resultado,
        "escopo": "leitura textual sobre a ponta de cada branch; cadeia encontrada = candidata para o kernel, nao certificado",
        "certificado_emitido": False,
    }


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print(__doc__)
        sys.exit(1)
    print(json.dumps(analisar(sys.argv[1:]), ensure_ascii=False, indent=1))
