#!/usr/bin/env python3
"""Nós das obrigações: grafo de implicações sobre todas as branches de vários repositórios Git.

Para cada alvo de closure.ALVOS acha (a) teoremas sem NENHUM argumento, (b) rotas cujas premissas
já têm, cada uma, um teorema sem argumentos com o mesmo enunciado, (c) rotas com uma só premissa aberta.
É leitura TEXTUAL (sem elaboração Lean): todo resultado é candidato a conferir no kernel, nunca certificado.
Arquivos com sorry/admit/axiom/native_decide ficam fora, assim como os projetos importados
(kernelaudit/…, imports/…) que declaram algum axioma. Premissas vindas de `variable` não são vistas
nas rotas (b) e (c).
"""
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import closure as C  # noqa: E402


def topo(t, sep):
    d, ult, partes = 0, 0, []
    for j, c in enumerate(t):
        if c in "([{⟨":
            d += 1
        elif c in ")]}⟩":
            d -= 1
        elif d == 0 and c == sep:
            partes.append(t[ult:j].strip())
            ult = j + 1
    partes.append(t[ult:].strip())
    return partes


def premissas_dos_binders(b):
    d, ini, hips = 0, None, []
    for j, c in enumerate(b):
        if c in "([{⦃":
            if d == 0:
                ini = j
            d += 1
        elif c in ")]}⦄":
            d -= 1
            g = b[ini:j + 1] if d == 0 and ini is not None else ""
            # Todo binder é hipótese: (h : P), mas também (K : Kernel), (r : Candidato), {x : T}, [Fact P].
            # Descartar binders de dados transformava "∀ r : Candidato, False" em "False" (ver lote Beal Q10).
            if g[:1] in "({⦃" and ":" in g:
                tipo = g[1:-1].split(":", 1)[1]
                if not re.fullmatch(r"\s*(?:Type|Sort)\b.*", tipo):
                    hips.append(" ".join(tipo.split()))
            elif g.startswith("["):
                corpo = g[1:-1]
                tipo = corpo.split(":", 1)[1] if re.match(r"\s*[^\W\d][\w']*\s*:", corpo) else corpo
                hips.append(" ".join(tipo.split()))
    return hips


def norm(t):
    # Tira só prefixos de namespace (maiúsculos: ATK., Filter., MCore.Beal.). Notação de ponto sobre termos
    # (`numeroD.vale`, `h.1`, `r.x`) fica: tirá-la fazia `numeroD.vale` e `um.vale` virarem o mesmo `vale`.
    t = " ".join(t.replace("_root_.", "").split())
    return re.sub(r"(?<![\w.'])(?:[A-Z][\w']*\.)+(?=[^\W\d])", "", t).strip("() ")


def projeto(repo, path):
    """Projeto importado a que o arquivo pertence (None = projeto principal do repositório)."""
    p = path.split("/")
    if p[0] == "kernelaudit":
        return (repo, "/".join(p[:3]))
    if p[0] == "imports":
        return (repo, "/".join(p[:2]))
    return None


# (repo, ramo) -> {caminho: sha}, preenchido por fontes(); usado para seguir imports dentro do mesmo ramo.
RAMOS = {}


def fontes(repos):
    textos, onde, todos = {}, {}, {}
    for d in repos:
        nome = os.path.basename(d.rstrip("/"))
        vistos = set()
        for r in C.git(d, "for-each-ref", "--format=%(refname:short)", "refs/heads").split():
            mapa = RAMOS.setdefault((nome, r), {})
            for ln in C.git(d, "ls-tree", "-r", r).splitlines():
                m, p = ln.split("\t", 1)
                if p.endswith(".lean"):
                    sha = m.split()[2]
                    onde.setdefault(sha, (nome, r, p))
                    todos.setdefault(sha, set()).add((nome, p))
                    mapa[p] = sha
                    vistos.add(sha)
        novos = sorted(s for s in vistos if s not in textos)
        if not novos:
            continue
        out = subprocess.run(["git", "-C", d, "cat-file", "--batch"], input=("\n".join(novos) + "\n").encode(),
                             capture_output=True, check=True).stdout
        i = 0
        while i < len(out):
            f = out.index(b"\n", i)
            sha, _, n = out[i:f].decode().split()
            textos[sha] = out[f + 1:f + 1 + int(n)].decode("utf-8", "replace")
            i = f + 2 + int(n)
    return textos, onde, todos


def analisar(repos):
    textos, onde, todos = fontes(repos)
    exatas, rotas, diretos = {}, {}, []
    # o mesmo arquivo pode existir em vários projetos: considerar todos os caminhos
    com_axiomas = {projeto(*loc) for sha, txt in textos.items()
                   if re.search(r"^\s*axiom\s", C.sem_comentarios(txt), re.M) for loc in todos[sha]} - {None}
    for sha, txt in textos.items():
        if any(projeto(*loc) in com_axiomas for loc in todos[sha]):
            continue
        s = C.sem_comentarios(txt)
        if re.search(r"\bsorry(?:Ax)?\b|\badmit\b|^\s*axiom\s|native_decide", s, re.M):
            continue
        externa = bool(re.search(r"^import\s+Main\b", s, re.M))
        for m in C.DECL.finditer(s):
            a = C.assinatura(s, m.end())
            if not a:
                continue
            b, tipo = a[0], " ".join(a[1].split())
            reg = {"teorema": m.group(1), "repo": onde[sha][0], "ramo": onde[sha][1], "arquivo": onde[sha][2],
                   "importa_prova_externa": externa}
            if not b.strip() and not any(c in tipo for c in "→↔"):
                n = norm(tipo)
                if not re.fullmatch(r"[a-z_]\w*", n):  # evita casar nomes locais como `vale`
                    if n not in exatas or externa < exatas[n]["importa_prova_externa"]:
                        exatas[n] = reg
                al = C.alvo_direto(tipo)
                if al:
                    diretos.append(dict(reg, linha=al[1], papel=al[0]))
            if tipo.startswith(("∀", "∃")):
                continue
            lados = topo(tipo, "↔")
            if len(lados) == 2:
                pares = [([lados[0]], lados[1]), ([lados[1]], lados[0])]
            else:
                p = topo(tipo, "→")
                pares = [(p[:-1], p[-1])]
            for ante, concl in pares:
                hips = premissas_dos_binders(b) + [x for x in ante if x]
                al = C.alvo_direto(concl)
                if al and hips:
                    rotas.setdefault((al[1], al[0], m.group(1), tuple(hips)), reg)
    fechaveis, uma = [], []
    for (linha, papel, _, hips), reg in rotas.items():
        abertas = [h for h in hips if norm(h) not in exatas]
        item = dict(reg, linha=linha, papel=papel, premissas=list(hips))
        if not abertas:
            usadas = [exatas[norm(h)] for h in hips]
            item["depende_de_prova_externa"] = reg["importa_prova_externa"] or any(
                u["importa_prova_externa"] or u["repo"].startswith("clay-riemann-proof") and
                u["arquivo"].startswith("integration/") for u in usadas)
            item["premissas_provadas_por"] = usadas
            fechaveis.append(item)
        elif len(abertas) == 1:
            uma.append(dict(item, premissa_aberta=abertas[0]))
    return {"arquivos": len(textos), "diretos": diretos, "fechaveis": fechaveis, "uma_aberta": uma}


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print(__doc__)
        sys.exit(1)
    print(json.dumps(analisar(sys.argv[1:]), ensure_ascii=False, indent=1))
