#!/usr/bin/env python3
"""CLOSURE: coordenador. Roda os agentes, varre a ponta de todas as branches e aponta onde intervir.

Uso (de atk-kernel/):
  git clone --bare --depth 1 --no-single-branch https://github.com/ShantiDraconis/M-Core /tmp/todas.git
  python3 -I mcnf/closure.py /tmp/todas.git

Busca textual: um candidato encontrado NAO e uma prova; so o kernel decide. Nao edita portoes,
obrigacoes nem status. Nao olha historico, so a ponta de cada branch, e so este repositorio."""
import json, os, re, subprocess, sys

AQUI = os.path.dirname(os.path.abspath(__file__))
RAIZ = os.path.dirname(AQUI)
OUT = os.path.join(AQUI, "closure")
AGENTES = ["agente_provador", "agente_mcnf", "agente_juiz", "agentes_equipe", "agentes21", "agentes42",
           "registro_agentes", "agente_certificador", "gerar_registro", "conexoes"]

# alvo -> (linha, papel)
ALVOS = {
    "RiemannHypothesis": ("RH", "enunciado"), "EnunciadosOficiais.RH": ("RH", "enunciado"),
    "BealConjecture": ("Beal", "enunciado"), "EnunciadosOficiais.Beal": ("Beal", "enunciado"),
    "ExclusaoResidualFinal": ("Beal", "O2"), "ExclusaoResidualDescida": ("Beal", "O2"),
    "ExclusaoResidualDescidaPairwise": ("Beal", "O2"),
    "FermatLastTheorem": ("Beal", "B2"), "DarmonMerel": ("Beal", "B8"),
    "NSReal": ("NS", "enunciado"), "ClayStatementA": ("NS", "enunciado"), "EnunciadosOficiais.NS": ("NS", "enunciado"),
    "EnstrophyAPrioriBound": ("NS", "O3"),
    "PneNP": ("PNP", "enunciado"), "EnunciadosOficiais.PNP": ("PNP", "enunciado"), "SATNotInP": ("PNP", "O4"),
    "HodgeConjecture": ("Hodge", "enunciado"), "HodgeOficial": ("Hodge", "enunciado"),
    "KnownCases": ("Hodge", "B5"), "MiddleCodimension": ("Hodge", "O5"),
    "BSDFull": ("BSD", "enunciado"), "ClayBSDCompleto": ("BSD", "enunciado"), "ClayBSD": ("BSD", "enunciado"),
    "GrossZagierKolyvagin": ("BSD", "B6"), "RankOpen": ("BSD", "O6"), "RefinedOpen": ("BSD", "O7"),
    "ClayYM": ("YM", "enunciado"), "YMClay": ("YM", "enunciado"),
    "OSReconstruction": ("YM", "B7"), "ConstructiveYM4D": ("YM", "O8"),
    "CrescimentoN": ("RH", "B10"), "Sete": ("todas", "raiz"),
}
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|protected|private)\s+)*(?:theorem|lemma)\s+([^\s({\[:]+)", re.M)


def sem_comentarios(s):
    s = re.sub(r"/-.*?-/", " ", s, flags=re.S)
    return re.sub(r"--[^\n]*", " ", s)


def assinatura(s, i):
    """(binders, tipo) de uma declaracao a partir da posicao apos o nome."""
    d, dois = 0, None
    for j in range(i, min(len(s), i + 4000)):
        c = s[j]
        if c in "([{⟨": d += 1
        elif c in ")]}⟩": d -= 1
        elif d == 0 and s.startswith(":=", j):
            return (s[i:dois].strip(), s[dois + 1:j].strip()) if dois is not None else None
        elif d == 0 and c == ":" and dois is None:
            dois = j
        elif d == 0 and c == "|" and dois is not None and s[j - 1] == "\n" + "":
            break
    return None


def alvo_direto(tipo):
    """O tipo e exatamente um alvo (sem seta, iff, negacao ou conjuncao)?"""
    t = " ".join(tipo.split())
    d = 0
    for c in t:
        if c in "([{⟨": d += 1
        elif c in ")]}⟩": d -= 1
        elif d == 0 and c in "→↔∨∧=≠∀∃¬": return None
    if re.match(r"(?:Filter\.)?Tendsto\s+(?:[\w.]*\.)?DN\s+(?:Filter\.)?atTop\s+\((?:𝓝|nhds)\s+0\)$", t): return "O1m", "RH", t
    cab = t.split(" ")[0]
    for nome in sorted(ALVOS, key=len, reverse=True):
        if cab == nome or cab.endswith("." + nome) or cab == "_root_." + nome:
            linha, papel = ALVOS[nome]
            return papel, linha, t
    return None


def git(repo, *a):
    return subprocess.run(["git", "-C", repo, *a], capture_output=True, text=True, check=True).stdout


def varrer(repo):
    ramos = git(repo, "for-each-ref", "--format=%(refname:short)", "refs/heads").split()
    blobs, na_main = {}, set()
    for r in ramos:
        for ln in git(repo, "ls-tree", "-r", r).splitlines():
            meta, path = ln.split("\t", 1)
            if not path.endswith(".lean"): continue
            sha = meta.split()[2]
            blobs.setdefault((sha, path), []).append(r)
            if r == "main": na_main.add(path)
    shas = sorted({s for s, _ in blobs})
    p = subprocess.run(["git", "-C", repo, "cat-file", "--batch"], input=("\n".join(shas) + "\n").encode(),
                       capture_output=True, check=True).stdout
    texto, i = {}, 0
    while i < len(p):
        fim = p.index(b"\n", i); sha, _, n = p[i:fim].decode().split(); n = int(n)
        texto[sha] = p[fim + 1:fim + 1 + n].decode("utf-8", "replace"); i = fim + 2 + n
    achados, fora = [], {}
    projeto = lambda p: "/".join(p.split("/")[:3]) if p.startswith("kernelaudit/") else p.split("/")[0]
    axiomas = {}
    for (sha, path) in blobs:
        for m in re.finditer(r"^\s*axiom\s+([^\s({\[:]+)", sem_comentarios(texto[sha]), re.M):
            axiomas.setdefault(projeto(path), set()).add(m.group(1))
    for (sha, path), rs in blobs.items():
        s = sem_comentarios(texto[sha])
        suspeito = bool(re.search(r"\bsorry(?:Ax)?\b|\badmit\b|^\s*axiom\s|native_decide", s, re.M))
        if path not in na_main:
            f = fora.setdefault(path, {"ramos": set(), "suspeito": False})
            f["ramos"].update(rs); f["suspeito"] |= suspeito
        for m in DECL.finditer(s):
            a = assinatura(s, m.end())
            if not a: continue
            binders, tipo = a
            # so sem hipoteses explicitas; variaveis de secao ainda exigem leitura humana
            if "(" in binders or "⦃" in binders or "[" in binders: continue
            al = alvo_direto(tipo)
            if al:
                achados.append({"papel": al[0], "linha": al[1], "teorema": m.group(1), "tipo": al[2][:110],
                                "arquivo": path, "ramos": len(rs), "ramo": "main" if "main" in rs else sorted(rs)[0],
                                "sorry_ou_axiom": suspeito,
                                "usa_axioma": sorted(x for x in axiomas.get(projeto(path), ()) if re.search(r"\b%s\b" % re.escape(x), s[m.end():m.end() + 900]))[:3],
                                "projeto_com_axiomas": bool(path.startswith("kernelaudit/") and axiomas.get(projeto(path)))})
    unicos = {}
    for a in achados:
        k = (a["papel"], a["teorema"], a["arquivo"], a["tipo"])
        if k not in unicos or a["ramo"] == "main": unicos[k] = a
    return ramos, len(blobs), sorted(unicos.values(), key=lambda a: (a["linha"], a["papel"], a["arquivo"])), fora


def main(argv):
    if len(argv) != 2: print(__doc__); return 1
    os.makedirs(OUT, exist_ok=True)
    rodadas = {}
    for a in AGENTES:
        r = subprocess.run([sys.executable, "-I", os.path.join(AQUI, a + ".py")], capture_output=True, text=True, cwd=RAIZ)
        rodadas[a] = r.returncode
    ug = subprocess.run([sys.executable, "scripts/universal_green.py"], capture_output=True, text=True, cwd=RAIZ).stdout
    resumo = json.loads(ug.strip().splitlines()[-1])
    ramos, n, achados, fora = varrer(argv[1])
    obl = {o["id"]: o["status"] for o in json.load(open(os.path.join(RAIZ, "scripts/obligations.json"), encoding="utf-8"))["obligations"]}
    res = {"ramos": len(ramos), "versoes_lean": n, "agentes_rc": rodadas, "auditor": resumo, "candidatos": achados,
           "arquivos_fora_da_main": {k: {"ramos": sorted(v["ramos"])[:3], "suspeito": v["suspeito"]} for k, v in sorted(fora.items())},
           "status_obrigacoes": obl}
    for a in achados:
        a["classe"] = ("INVALIDO: sorry/axiom no arquivo" if a["sorry_ou_axiom"] else
                       "INVALIDO: usa axioma declarado" if a["usa_axioma"] else
                       "SUSPEITO: projeto declara axiomas" if a["projeto_com_axiomas"] else "A VERIFICAR NO KERNEL")
    json.dump(res, open(os.path.join(OUT, "closure.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(f"ramos={len(ramos)} versoes_lean={n} candidatos={len(achados)} fora_da_main={len(fora)}")
    print("agentes com falha:", [a for a, c in rodadas.items() if c] or "nenhum")
    print("auditor:", {k: resumo.get(k) for k in ("LINES_GREEN", "FINAL_ROOT", "BRIDGES_IN_KERNEL")})
    for a in achados:
        print(f"{a['linha']:6} {a['papel']:9} {a['teorema'][:38]:38} {a['arquivo'].split('atk-kernel/')[-1][:46]:46} "
              f"[{a['ramo'][:30]}] {a['classe']}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
