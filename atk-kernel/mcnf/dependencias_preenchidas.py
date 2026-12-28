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


def declaracoes():
    out = []
    for f in sorted(glob.glob(ATK + "/ATK/**/*.lean", recursive=True)):
        src = open(f, encoding="utf-8").read()
        mod = os.path.relpath(f, ATK)[:-5].replace(os.sep, ".")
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


def casa(tipo, concl):
    if "↔" in concl or concl.startswith("¬"):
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
                      "descarregadas": 0}}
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
    md += ["", "## Condições do índice", "", "| Condição | Estado | Peça |", "|---|---|---|"]
    for c in cond:
        md.append(f"| {c['condicao']} | {c['estado']} | {c['peca']} |")
    open(os.path.join(RAIZ, "registro/DEPENDENCIAS_PREENCHIDAS.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")
    print(json.dumps(out["resumo"], ensure_ascii=False))


if __name__ == "__main__":
    sys.exit(main())
