#!/usr/bin/env python3
"""Preenche cada dependência pendente do FINAL_ROOT com arquivo, teorema e parâmetro exatos.

Uso (da raiz do repositório): python3 -I atk-kernel/mcnf/dependencias_preenchidas.py

Para cada obrigação pendente de registro/GLOBAL_STATE.json (estado diferente de VERIFIED e
CLOSED_MATH) procura, no núcleo atk-kernel/ATK na HEAD, teoremas cuja CONCLUSÃO é o tipo da
obrigação. Cada produtor vem com as hipóteses exatas (o parâmetro que falta), o módulo, o estado no
kernel (registro/KERNEL_DELTA.json) e o primeiro commit em que o teorema aparece no histórico.

Nada é promovido: o estado de cada obrigação é copiado do registro. Um produtor só descarregaria a
obrigação se não tivesse hipóteses, estivesse sobre o modelo designado e o módulo tivesse sido
aceito pelo kernel; nenhum caso assim existe hoje, e o arquivo diz por quê em cada linha.
Saídas: registro/DEPENDENCIAS_PREENCHIDAS.json e .md, sem nulos.
"""
import glob, hashlib, json, os, re, subprocess, sys
from datetime import date

RAIZ = os.getcwd()
ATK = os.path.join(RAIZ, "atk-kernel")
GS = json.load(open(os.path.join(RAIZ, "registro/GLOBAL_STATE.json"), encoding="utf-8"))
KD = json.load(open(os.path.join(RAIZ, "registro/KERNEL_DELTA.json"), encoding="utf-8"))["modulos"]
MOTOR = os.path.join(RAIZ, "pesquisa/motor_goals/resultados/final.json")
FECHADOS = {"VERIFIED", "CLOSED_MATH"}
VACUO = re.compile(r"modeloVacuo|modeloVazio|vacuous|trivialHodge|trivialYM")


PROV = json.load(open(os.path.join(ATK, "audits/provenance.json"), encoding="utf-8"))["files"]


def _sha(rel):
    f = os.path.join(ATK, rel)
    return hashlib.sha256(open(f, "rb").read()).hexdigest() if os.path.exists(f) else ""


def _fecho(mod):
    v, pilha = set(), [mod]
    while pilha:
        a = os.path.join(ATK, pilha.pop().replace(".", "/") + ".lean")
        src = open(a, encoding="utf-8").read() if os.path.exists(a) else ""
        for x in re.findall(r"^import\s+(\S+)", src, re.M):
            if x.startswith("ATK.") and x not in v:
                v.add(x)
                pilha.append(x)
    return v


def kernel(mod):
    """COMPILADO (gate, mesmo sha da HEAD), ACEITO_NO_FECHO_AUDITADO (arquivo e fecho iguais ao
    audits/provenance.json), COMPILADO_EM_VERSAO_ANTERIOR ou SEM_REGISTRO_KERNEL."""
    rel = mod.replace(".", "/") + ".lean"
    v = KD.get(mod)
    if isinstance(v, dict) and v.get("estado") == "COMPILADO":
        return "COMPILADO" if v.get("sha256") == _sha(rel) else "COMPILADO_EM_VERSAO_ANTERIOR"
    if PROV.get(rel) == _sha(rel) and all(PROV.get(x.replace(".", "/") + ".lean") == _sha(x.replace(".", "/") + ".lean")
                                         for x in _fecho(mod)):
        return "ACEITO_NO_FECHO_AUDITADO"
    if isinstance(v, dict):
        return str(v.get("estado", "SEM_REGISTRO_KERNEL"))
    return "SEM_REGISTRO_KERNEL"


def corta(sig):
    d, cut = 0, -1
    for i, ch in enumerate(sig):
        if ch in "([{⟨":
            d += 1
        elif ch in ")]}⟩":
            d -= 1
        elif ch == ":" and d == 0 and sig[i + 1:i + 2] != "=":
            return i
    return cut


EXTERNOS = ("Main", "GrhLean", "Grh")


def importa_externo():
    """Módulos ATK cujo fecho de imports alcança uma prova externa (ex.: `import Main`, o grh-lean): ficam fora."""
    imps = {}
    for f in glob.glob(ATK + "/ATK/**/*.lean", recursive=True):
        mod = os.path.relpath(f, ATK)[:-5].replace(os.sep, ".")
        imps[mod] = re.findall(r"^import\s+(\S+)", open(f, encoding="utf-8").read(), re.M)
    ext, mudou = {m for m, i in imps.items() if any(x.split(".")[0] in EXTERNOS for x in i)}, True
    while mudou:
        mudou = False
        for m, i in imps.items():
            if m not in ext and any(x in ext for x in i):
                ext.add(m)
                mudou = True
    return ext


def declaracoes():
    out = []
    ext = importa_externo()
    for f in sorted(glob.glob(ATK + "/ATK/**/*.lean", recursive=True)):
        src = open(f, encoding="utf-8").read()
        mod = os.path.relpath(f, ATK)[:-5].replace(os.sep, ".")
        if mod in ext:
            continue
        for m in re.finditer(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                             r"(theorem|lemma)\s+(\S+)([\s\S]*?):=", src):
            sig = m.group(3)
            cut = corta(sig)
            if cut < 0:
                continue
            out.append({"modulo": mod, "arquivo": os.path.relpath(f, RAIZ), "teorema": m.group(2),
                        "linha": src[:m.start()].count("\n") + 1,
                        "hipoteses": " ".join(sig[:cut].split()),
                        "conclusao": " ".join(sig[cut + 1:].split())})
    return out


def alvo(concl):
    """Parte depois do último → em profundidade 0 (o que o teorema de fato conclui)."""
    d, ult = 0, -1
    for i, ch in enumerate(concl):
        if ch in "([{⟨":
            d += 1
        elif ch in ")]}⟩":
            d -= 1
        elif ch == "→" and d == 0:
            ult = i
    return concl[ult + 1:].strip() if ult >= 0 else concl.strip()


def casa(tipo, concl):
    if "↔" in concl or concl.startswith("¬"):
        return False
    concl = alvo(concl)
    if concl.startswith("¬"):
        return False
    if tipo.startswith("Filter.Tendsto"):
        return "Tendsto DN atTop (𝓝 0)" in concl or "Tendsto ATK.Conditional.Riemann.DN" in concl
    curto = tipo.split(".")[-1]
    return re.search(r"(^|[\s(.])" + re.escape(curto) + r"(\s|$|\))", concl) is not None


def primeiro_commit(arquivo, teorema):
    nome = teorema.split(".")[-1]
    r = subprocess.run(["git", "-C", RAIZ, "log", "--all", "--reverse", "--format=%h %as",
                        "-S", "theorem " + nome, "--", arquivo], capture_output=True, text=True)
    linhas = [l for l in r.stdout.splitlines() if l.strip()]
    return linhas[0] if linhas else "sem registro no histórico deste caminho"


def classe(p, obrig_ids_por_tipo):
    alvo = p["hipoteses"] + " " + p["conclusao"]
    if VACUO.search(alvo):
        return "MODELO_VACUO", "modelo vácuo ou trivial: não descarrega a obrigação sobre o modelo designado"
    if p["conclusao"].lstrip().startswith(("∃", "(∃")):
        return "TESTEMUNHA_DE_MODELO", "existe um modelo onde vale; não é o modelo designado"
    if not p["hipoteses"]:
        return "IMPLICACAO", "a conclusão é uma implicação; o antecedente é o parâmetro que falta"
    usadas = sorted(set(i for t, i in obrig_ids_por_tipo.items() if re.search(r"\b" + re.escape(t) + r"\b", p["hipoteses"])))
    if usadas:
        return "CONDICIONAL_EM_OBRIGACAO", "depende das obrigações " + ", ".join(usadas)
    return "CONDICIONAL", "as hipóteses são o parâmetro que falta"


def motor():
    if not os.path.exists(MOTOR):
        return {}
    d = json.load(open(MOTOR, encoding="utf-8"))
    out = {}
    for a in d.get("alvos", []):
        for b in a.get("bloqueios", []):
            if b.get("tipo") == "OBRIGACAO_REGISTRO":
                out[b["id"]] = {"folha_minima_lean": a.get("folha_minima_lean", ["sem folha registrada"]),
                                "classe_da_reducao": str(a.get("classe_da_reducao", a.get("resultado", "sem classe"))),
                                "certificado": str((a.get("certificado_reducao") or {}).get("teorema", "sem certificado")),
                                "fonte": "pesquisa/motor_goals/resultados/final.json"}
    return out


def cabecas(hip):
    """Tipo de cada binder explícito (x : T) das hipóteses; binders de modelo ficam de fora (são parâmetro)."""
    out = []
    d, ini = 0, -1
    for i, ch in enumerate(hip):
        if ch == "(":
            if d == 0:
                ini = i
            d += 1
        elif ch == ")":
            d -= 1
            if d == 0 and ini >= 0:
                b = hip[ini + 1:i]
                if " : " in b:
                    t = b.split(" : ", 1)[1].strip()
                    if not re.match(r"^[\w.]*Model(\.\{[^}]*\})?$", t):
                        out.append(t)
    return out


def rota(linha, decls, pend_curto):
    """O que falta para a obrigação virar prova incondicional, pela rota de menos hipóteses."""
    oid, t = linha["id"], linha["tipo_lean"]
    curto = t.split(".")[-1] if not t.startswith("Filter") else "Tendsto DN atTop"
    conds = [p for p in linha["produtores"] if p["classe"] in ("CONDICIONAL", "CONDICIONAL_EM_OBRIGACAO", "IMPLICACAO")]
    if not conds:
        return {"situacao": "SEM_ROTA", "melhor_produtor": "nenhum",
                "falta": "não existe no núcleo teorema que conclua o tipo; falta o próprio enunciado mínimo como prova",
                "hipoteses_a_descarregar": [], "equivalencias": []}
    melhor = min(conds, key=lambda p: (len(cabecas(p["hipoteses"])) or (1 if p["classe"] == "IMPLICACAO" else 0),
                                       p["kernel"] not in ("COMPILADO", "ACEITO_NO_FECHO_AUDITADO"), len(p["hipoteses"])))
    hs = cabecas(melhor["hipoteses"]) or ([melhor["conclusao"].split("→")[0].strip()] if melhor["classe"] == "IMPLICACAO" else [])
    itens, equiv_total = [], []
    for h in hs:
        cab = re.split(r"[\s(]", h.strip())[0].split(".")[-1]
        eqs = []
        for d in decls:
            c = d["conclusao"]
            if "↔" in c and re.search(r"\b" + re.escape(cab) + r"\b", c) and re.search(re.escape(curto), c):
                eqs.append(f"{d['arquivo']}:{d['linha']} {d['teorema']}")
        prova = [f"{d['arquivo']}:{d['linha']} {d['teorema']}" for d in decls
                 if not d["hipoteses"] and d["conclusao"].strip() == h.strip()]
        ob = pend_curto.get(cab, "")
        if prova:
            sit = "HIPOTESE_JA_PROVADA_SEM_HIPOTESES"
        elif ob:
            sit = "E_OUTRA_OBRIGACAO_PENDENTE"
        elif eqs:
            sit = "EQUIVALENTE_A_OBRIGACAO"
        else:
            sit = "HIPOTESE_ABERTA"
        itens.append({"hipotese": h, "situacao": sit, "obrigacao": ob or "nenhuma",
                      "equivalencias": eqs[:5], "provas_sem_hipotese": prova[:3]})
        equiv_total += eqs[:5]
    if any(i["situacao"] == "HIPOTESE_JA_PROVADA_SEM_HIPOTESES" for i in itens) and \
            all(i["situacao"] == "HIPOTESE_JA_PROVADA_SEM_HIPOTESES" for i in itens):
        sit = "LIGAVEL_POR_COMPOSICAO"
        falta = "compor o produtor com as provas sem hipótese listadas e compilar no kernel"
    elif any(i["situacao"] == "EQUIVALENTE_A_OBRIGACAO" for i in itens):
        sit = "HIPOTESE_EQUIVALENTE_AO_PROBLEMA"
        falta = "a hipótese é equivalente à própria obrigação no núcleo: descarregá-la é provar o problema"
    elif any(i["situacao"] == "E_OUTRA_OBRIGACAO_PENDENTE" for i in itens):
        sit = "DEPENDE_DE_OUTRA_OBRIGACAO"
        falta = "descarregar antes " + ", ".join(sorted({i["obrigacao"] for i in itens if i["obrigacao"] != "nenhuma"}))
    else:
        sit = "HIPOTESE_ABERTA"
        falta = "provar a hipótese do produtor (ou refutá-la) com prova interna aceita pelo kernel"
    return {"situacao": sit, "melhor_produtor": f"{melhor['arquivo']}:{melhor['linha']} {melhor['teorema']}",
            "kernel_do_produtor": melhor["kernel"], "falta": falta, "hipoteses_a_descarregar": itens,
            "equivalencias": equiv_total[:5]}


def main():
    obs = GS["obrigacoes"]
    pend = {k: v for k, v in obs.items() if isinstance(v, dict) and v.get("estado") not in FECHADOS}
    tipos = {k: str(v.get("enunciado_lean", v.get("tipo_lean", ""))) for k, v in pend.items()}
    curto = {t.split(".")[-1]: i for i, t in tipos.items() if t and not t.startswith("Filter")}
    decls = declaracoes()
    mot = motor()
    linhas = []
    for oid, ob in pend.items():
        t = tipos[oid]
        prods = []
        for d in decls:
            if not t or not casa(t, d["conclusao"]):
                continue
            p = dict(d)
            p["kernel"] = kernel(d["modulo"])
            p["primeiro_commit"] = primeiro_commit(d["arquivo"], d["teorema"])
            p["classe"], p["leitura"] = classe(d, {k: v for k, v in curto.items() if v != oid})
            p["descarrega"] = False
            prods.append(p)
        prods.sort(key=lambda p: (p["classe"] != "CONDICIONAL_EM_OBRIGACAO", p["kernel"] != "COMPILADO", p["modulo"]))
        linhas.append({
            "id": oid, "estado": ob["estado"], "tipo_lean": t or "sem tipo Lean no registro",
            "produtores": prods,
            "preenchimento": ("PRODUTORES_CONDICIONAIS" if any(p["classe"].startswith("CONDICIONAL") or p["classe"] == "IMPLICACAO" for p in prods)
                              else "SO_TESTEMUNHA_OU_VACUO" if prods else "SEM_PECA"),
            "motor_goals": mot.get(oid, {"folha_minima_lean": ["não processado pelo motor"], "classe_da_reducao": "sem classe",
                                         "certificado": "sem certificado", "fonte": "pesquisa/motor_goals/resultados/final.json"}),
            "estado_mantido_porque": "nenhum produtor sem hipóteses sobre o modelo designado com módulo aceito pelo kernel",
        })
    for l in linhas:
        l["rota_incondicional"] = rota(l, decls, curto)
    idx = GS["FINAL_ROOT"]["condicoes_VERIFIED_INDEX"]
    cond = []
    for k, v in idx.items():
        if not isinstance(v, dict) or v.get("estado") in FECHADOS:
            continue
        cond.append({"condicao": k, "estado": v["estado"], "motivo_registro": str(v.get("motivo", "sem motivo"))})
    nota_idx = {
        "covered": "ATK/FinalRootSpec.lean, final_root_real_nonempty_iff: o índice ⟨fun _ => True, fun _ _ => False⟩ cobre a única obrigação de SReal (Obligation := Unit); módulo COMPILADO. Para o índice de 26 nós do registro não há peça.",
        "wellFounded_dependency": "ATK/FinalRootSpec.lean, final_root_real_nonempty_iff: WellFounded.intro para a relação vazia de SReal; módulo COMPILADO. A boa fundação do grafo de 26 nós do registro não está em Lean.",
        "faithful": "L3 e L5: só existem modelos vácuos ou triviais (ATK/ModelFidelity.lean, ATK/F1YM.lean); não servem como modelo genuíno.",
    }
    for c in cond:
        c["peca"] = nota_idx.get(c["condicao"], "SEM_PECA no núcleo")
    out = {"schema": "dependencias_preenchidas/v1", "gerado_em": date.today().isoformat(),
           "regra": "estado copiado do registro; produtor descarrega só sem hipóteses, sobre o modelo designado, com módulo aceito pelo kernel",
           "fontes": ["registro/GLOBAL_STATE.json", "registro/KERNEL_DELTA.json", "atk-kernel/ATK (HEAD)",
                      "pesquisa/motor_goals/resultados/final.json", "git log -S (histórico do M-Core)"],
           "obrigacoes": linhas, "condicoes_indice": cond,
           "resumo": {"pendentes": len(linhas),
                      "com_produtor_condicional": sum(l["preenchimento"] == "PRODUTORES_CONDICIONAIS" for l in linhas),
                      "so_testemunha_ou_vacuo": sum(l["preenchimento"] == "SO_TESTEMUNHA_OU_VACUO" for l in linhas),
                      "sem_peca": sum(l["preenchimento"] == "SEM_PECA" for l in linhas),
                      "descarregadas": 0,
                      "rotas": {}}}
    for l in linhas:
        k = l["rota_incondicional"]["situacao"]
        out["resumo"]["rotas"][k] = out["resumo"]["rotas"].get(k, 0) + 1
    json.dump(out, open(os.path.join(RAIZ, "registro/DEPENDENCIAS_PREENCHIDAS.json"), "w", encoding="utf-8"),
              ensure_ascii=False, indent=1)
    md = ["# Dependências preenchidas do FINAL_ROOT", "",
          f"Gerado por `atk-kernel/mcnf/dependencias_preenchidas.py` em {out['gerado_em']}. Nenhum estado mudou: "
          "nenhum produtor está sem hipóteses sobre o modelo designado.", "",
          "| Id | Estado | Preenchimento | Produtor principal (arquivo, teorema) | Parâmetro que falta | Kernel |", "|---|---|---|---|---|---|"]
    for l in linhas:
        if l["produtores"]:
            p = l["produtores"][0]
            hip = " ".join((p["hipoteses"] or "antecedente da implicação").split())
            md.append(f"| {l['id']} | {l['estado']} | {l['preenchimento']} ({len(l['produtores'])}) | `{p['arquivo']}:{p['linha']}` `{p['teorema']}` | `{hip[:120]}` | {p['kernel']} |")
        else:
            folha = " ".join("; ".join(l["motor_goals"]["folha_minima_lean"]).split())[:120]
            md.append(f"| {l['id']} | {l['estado']} | SEM_PECA | sem produtor no núcleo | `{folha}` | sem módulo |")
    md += ["", "## O que falta para cada uma virar prova incondicional", "",
           "| Id | Situação | Melhor produtor | Hipótese a descarregar | Falta |", "|---|---|---|---|---|"]
    for l in linhas:
        r = l["rota_incondicional"]
        hs = "; ".join(" ".join(h["hipotese"].split())[:110] for h in r["hipoteses_a_descarregar"]) or "o próprio enunciado"
        md.append(f"| {l['id']} | {r['situacao']} | `{r['melhor_produtor']}` | `{hs}` | {r['falta']} |")
    md += ["", "## Condições do índice", "", "| Condição | Estado | Peça |", "|---|---|---|"]
    for c in cond:
        md.append(f"| {c['condicao']} | {c['estado']} | {c['peca']} |")
    open(os.path.join(RAIZ, "registro/DEPENDENCIAS_PREENCHIDAS.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")
    print(json.dumps(out["resumo"], ensure_ascii=False))


if __name__ == "__main__":
    sys.exit(main())
