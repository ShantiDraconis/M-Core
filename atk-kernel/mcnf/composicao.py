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


SUJO = re.compile(r"\bsorry(?:Ax)?\b|\badmit\b|^\s*(?:private\s+|protected\s+)?axiom\s|native_decide|implemented_by|"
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


# Bibliotecas de base: import delas não torna o arquivo dependente de pacote do ecossistema.
BASE = ("Mathlib", "Std", "Batteries", "Lean", "Init", "Aesop", "Qq", "Plausible", "ProofWidgets",
        "LeanSearchClient", "ImportGraph", "Lake")
DEFINE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|protected|private|partial|unsafe)\s+)*"
                    r"(?:def|abbrev|structure|class(?:\s+inductive)?|inductive|opaque|axiom|instance)\s+"
                    r"([^\s({\[:]+)", re.M)
IDENT = re.compile(r"[^\W\d][\w']*")
BLOCO = re.compile(r"^\s*(namespace|section|end)\b[ \t]*([^\s-]*)", re.M)


def espacos(t):
    """[(posição, namespace corrente)] em ordem: segue namespace/section/end."""
    pilha, out = [], [(0, "")]
    for m in BLOCO.finditer(t):
        tipo, nome = m.group(1), m.group(2)
        if tipo == "namespace":
            pilha.extend(("n", x) for x in nome.split(".") if x)
        elif tipo == "section":
            pilha.append(("s", nome))
        elif pilha:
            k = len(nome.split(".")) if nome and pilha[-1][0] == "n" else 1
            del pilha[-k:]
        out.append((m.end(), ".".join(x for k, x in pilha if k == "n")))
    return out


def ns_em(marcas, pos):
    atual = ""
    for p, ns in marcas:
        if p > pos:
            break
        atual = ns
    return atual


def definicoes(t):
    """{nome curto: {nome qualificado}} das definições do arquivo."""
    marcas, out = espacos(t), {}
    for m in DEFINE.finditer(t):
        ns, nome = ns_em(marcas, m.start()), m.group(1).replace("_root_.", "")
        q = (ns + "." + nome) if ns and not m.group(1).startswith("_root_.") else nome
        out.setdefault(nome.split(".")[-1], set()).add(q)
    return out


def resolver(defs_curto, ns):
    """Escolhe, como o Lean, a definição do namespace mais interno que contém `ns`; sem escolha, todas."""
    melhores, prof = [], -1
    for q, sha in defs_curto:
        pref = q.rsplit(".", 1)[0] if "." in q else ""
        if pref == "" or ns == pref or ns.startswith(pref + "."):
            d = len(pref.split(".")) if pref else 0
            if d > prof:
                melhores, prof = [(q, sha)], d
            elif d == prof:
                melhores.append((q, sha))
    return tuple(sorted(melhores or defs_curto))


def contexto_por_ramo(textos):
    """Para cada (repo, ramo, sha) devolve (externo, definicoes_visiveis).

    externo: o arquivo, NESTE ramo, importa (transitivamente) prova externa (Main, GRH, FLT, Theorems.*) ou um
    módulo que não está no ramo e não é biblioteca de base (pacote: outro repositório fixado por commit). Nos dois
    casos o que o arquivo prova não é prova interna verificável a partir deste ramo.
    definicoes_visiveis: nome curto -> tupla dos blobs do ramo que o definem (para não casar `Gap` de um
    repositório com `Gap` de outro: o mesmo texto com definições diferentes é outro enunciado)."""
    limpo = {sha: C.sem_comentarios(t) for sha, t in textos.items()}
    direto = {sha: bool(EXTERNO.search(t)) for sha, t in limpo.items()}
    imps = {sha: IMPORT.findall(t) for sha, t in limpo.items()}
    nomes = {sha: definicoes(t) for sha, t in limpo.items()}
    out = {}
    for (repo, ramo), mapa in N.RAMOS.items():
        sufixos, defs = {}, {}
        for caminho, sha in mapa.items():
            partes = caminho.split("/")
            for i in range(len(partes)):
                sufixos.setdefault("/".join(partes[i:]), []).append(sha)
            for n, qs in nomes.get(sha, {}).items():
                defs.setdefault(n, set()).update((q, sha) for q in qs)
        defs = {n: tuple(sorted(v)) for n, v in defs.items()}
        memo, chave_de = {}, {}

        def fecho(sha, pilha=()):
            """id do fecho de imports de `sha` neste ramo (internado em FECHOS: id -> frozenset de blobs)."""
            if sha in chave_de:
                return chave_de[sha]
            if sha in pilha:
                return None
            filhos = []
            for m in imps.get(sha, ()):
                for d in sufixos.get(m.replace(".", "/") + ".lean", ()):
                    f = fecho(d, pilha + (sha,))
                    if f is not None:
                        filhos.append(f)
            k = (sha, tuple(sorted(set(filhos))))
            if k not in FECHO_ID:
                FECHO_ID[k] = len(FECHOS)
                FECHOS.append(frozenset({sha}).union(*(FECHOS[f] for f in k[1])))
            chave_de[sha] = FECHO_ID[k]
            return chave_de[sha]

        def visita(sha, pilha=()):
            if sha in memo:
                return memo[sha]
            if sha in pilha or sha not in limpo:
                return False
            r = direto[sha]
            for m in imps[sha]:
                alvo = m.replace(".", "/") + ".lean"
                if alvo in sufixos:
                    r = r or any(visita(d, pilha + (sha,)) for d in sufixos[alvo])
                elif m.split(".")[0] not in BASE:
                    r = True
            memo[sha] = r
            return r

        for caminho, sha in mapa.items():
            out[(repo, ramo, sha)] = (visita(sha), defs, caminho, FECHOS[fecho(sha)])
    return out


# fechos de import internados entre ramos: o mesmo arquivo com os mesmos imports resolvidos tem o mesmo fecho
FECHOS, FECHO_ID = [], {}


QUALIF = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")


def chave(n, defs_usadas, ns="", raw=None):
    """Enunciado normalizado + as definições locais (nome qualificado@blob) de que ele depende, resolvidas como o
    Lean: o nome escrito (`Beal.produtor`) é sufixo do qualificado e, entre os candidatos, vence o namespace mais
    interno que contém o da declaração. Sem definição local = só nomes de base (Mathlib): chave global."""
    comps = set()
    for tok in QUALIF.findall((raw or n).replace("_root_.", "")):
        partes = tok.split(".")
        curto = partes[-1]
        cand = [(q, sha) for q, sha in defs_usadas.get(curto, ()) if q == tok or q.endswith("." + tok)]
        if curto in defs_usadas and (cand or "." not in tok):
            comps.add(",".join(f"{q}@{sha[:7]}" for q, sha in resolver(cand or defs_usadas[curto], ns)))
            continue
        # Notação de ponto sobre um termo local com nome maiúsculo: em `ATK.ZetaSimetria.Z.Infinite` o termo é
        # `ATK.ZetaSimetria.Z` e `Infinite` é `Set.Infinite`. N.norm tira os prefixos maiúsculos como se fossem
        # namespaces, e o enunciado vira só `Infinite`; sem a definição do prefixo na chave, `Z.Infinite` (zeros
        # de ζ, provado) casava com `ForaSet.Infinite` (zeros fora da linha) e o compositor derivava ¬RH e False
        # (ciclo de 29/12/2026 00:52). O prefixo mais longo que é definição visível entra na chave.
        for i in range(len(partes) - 1, 0, -1):
            pref = ".".join(partes[:i])
            cand = [(q, sha) for q, sha in defs_usadas.get(partes[i - 1], ()) if q == pref or q.endswith("." + pref)]
            if cand:
                comps.add(",".join(f"{q}@{sha[:7]}" for q, sha in resolver(cand, ns)))
                break
    if not comps:
        return n
    return n + " ⟦" + ";".join(sorted(comps)) + "⟧"


def coletar(repos):
    textos, onde, todos = N.fontes(repos)
    com_axiomas = {N.projeto(*loc) for sha, txt in textos.items()
                   if re.search(r"^\s*axiom\s", C.sem_comentarios(txt), re.M) for loc in todos[sha]} - {None}
    ruim = contaminados(textos, todos)
    ctx = contexto_por_ramo(textos)
    ocorr = {}
    for (repo, ramo, sha), v in ctx.items():
        ocorr.setdefault(sha, []).append((repo, ramo, v))
    ESTATISTICA.update(arquivos_sujos_ou_que_importam_sujos=sum(ruim.values()), arquivos_com_hipotese_oculta=0,
                       contextos_de_definicao=0)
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
        decls, marcas = [], espacos(s)
        for m in C.DECL.finditer(s):
            a = C.assinatura(s, m.end())
            if a:
                decls.append((m.group(1), a[0], " ".join(a[1].split()), ns_em(marcas, m.start())))
        if not decls:
            continue
        usados = {i.split(".")[-1] for i in QUALIF.findall(" ".join(b + " " + t for _, b, t, _ in decls))} | \
            set(IDENT.findall(" ".join(b + " " + t for _, b, t, _ in decls)))
        contextos = {}
        for repo, ramo, (ext_ramo, defs, caminho, alcance) in ocorr.get(sha, []):
            # só definições do próprio arquivo e do seu fecho de imports neste ramo são visíveis
            visiveis = {i: v for i in usados if i in defs for v in [tuple(x for x in defs[i] if x[1] in alcance)] if v}
            k = (ext_ramo, tuple(sorted(visiveis.items())))
            contextos.setdefault(k, (repo, ramo, caminho, visiveis, ext_ramo))
        ESTATISTICA["contextos_de_definicao"] += len(contextos)
        for repo, ramo, caminho, visiveis, ext_ramo in contextos.values():
            for nome, b, tipo, ns in decls:
                reg = {"teorema": nome, "repo": repo, "ramo": ramo, "arquivo": caminho,
                       "importa_prova_externa": ext_ramo}

                def anota(raw):
                    n = N.norm(raw)
                    if not n:
                        return n
                    k = chave(n, visiveis, ns, raw)
                    cru.setdefault(k, raw)
                    al = C.alvo_direto(raw)
                    if al:
                        alvos.setdefault(k, set()).add((al[1], al[0]))
                    return k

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
                    regras.append({"premissas": pn, "conclusao": cn, "reg": reg,
                                   "tipo": "equivalencia" if len(lados) == 2 else "implicacao"})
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
