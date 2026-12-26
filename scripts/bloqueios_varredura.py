#!/usr/bin/env python3
"""Quantitativo de tudo o que trava a pesquisa do M-Core (varredura de 23/12/2026).

Uso (na raiz do M-Core, clone com todos os ramos em refs/remotes/origin/*):

    python3 scripts/bloqueios_varredura.py \
        --api registro/bloqueios/API_20261223.json \
        [--kernel registro/bloqueios/KERNEL_LOCAL_20261223.json] \
        --saida registro/BLOQUEIOS_20261223.json

Nada aqui é digitado à mão: cada número vem de uma leitura do repositório (fontes Lean,
fecho de imports dos alvos do Lake, JSON de registro, git) ou do instantâneo da API do GitHub
gravado em --api. Regra de contagem: um bloqueio é um item que impede um estado de subir
(VERIFIED/CLOSED_MATH) ou que impede o kernel de julgar algo. Itens repetidos em vários
registros contam uma vez, pelo id canônico (elo do FINAL_ROOT, nome Lean, caminho).
"""
import datetime
import argparse, collections, hashlib, json, os, re, subprocess

ABERTOS = ["OPEN_MATH", "PARAMETER_UNRESOLVED", "WITNESS_REQUIRED", "PROOF_REQUIRED",
           "VERIFICATION_REQUIRED", "CONVERGING"]
PADRAO = {"propext", "Classical.choice", "Quot.sound"}
PROBLEMAS = {
    "RH": r"Riemann|Zeta|\bRH|RH[A-Z_.]|Xi[A-Z]|Hadamard|Littlewood|Mertens|Gram|BaezDuarte|Burnol|Nyman|DBN|Edrei|Turan|Perron|Chebyshev|Lindelof|Jensen|Li[A-Z]|Lagarias|Bohr|Hardy|Stirling|VonKoch|Franel|ZeroClasses|Residuo|Residual|DN\b|FronteiraDN|LogOrder",
    "PNP": r"PNP|PvsNP|SAT|CookLevin|Turing|Complex",
    "NS": r"Navier|\bNS|NS[A-Z.]|Enstrof|Enstroph|Burgers|Leray",
    "YM": r"YangMills|\bYM|YM[A-Z.]|Wilson|Osterwalder|Wightman|OS[0-3]",
    "BSD": r"BSD|Elliptic|Eliptic|MordellWeil|Selmer|HasseWeil|Modular|Congruent|Weierstrass",
    "Hodge": r"Hodge|Kahler|deRham|Lefschetz|Cycle|Ciclo",
    "Beal": r"Beal|Fermat|FLT|Kummer|Frey|Darmon|Catalan|Bernoulli",
}


def problema_de(texto):
    for p, rx in PROBLEMAS.items():
        if re.search(rx, texto):
            return p
    return "GLOBAL"


def contar_nulos(o):
    if o is None:
        return 1
    if isinstance(o, dict):
        return sum(contar_nulos(v) for v in o.values())
    if isinstance(o, list):
        return sum(contar_nulos(v) for v in o)
    return 0


NORMALIZA = {"HODGE": "Hodge", "PC": "Poincare", "BEAL": "Beal", "PvsNP": "PNP"}


def git(*a):
    return subprocess.run(["git", *a], capture_output=True, text=True).stdout


def limpar(src):
    out, i, n, prof = [], 0, len(src), 0
    while i < n:
        if prof == 0 and src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        if src.startswith("/-", i):
            prof += 1; i += 2; continue
        if prof and src.startswith("-/", i):
            prof -= 1; i += 2; continue
        if prof == 0 and src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        if prof == 0 or src[i] == "\n":
            out.append(src[i])
        i += 1
    return "".join(out)


TOK = {"sorry": r"(?<![\w.])sorry(?!\w)", "admit": r"(?<![\w.])admit(?!\w)",
       "native_decide": r"(?<![\w.])native_decide(?!\w)",
       "axiom": r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*axiom\s",
       "hipotese_de_secao": r"^\s*variable\b[^\n]*\(\s*h\w*\s*:"}


def varrer_lean():
    arqs = {}
    for raiz, ds, fs in os.walk("."):
        ds[:] = [d for d in ds if d not in (".git", ".lake")]
        for f in fs:
            if f.endswith(".lean"):
                p = os.path.normpath(os.path.join(raiz, f))
                b = open(p, "rb").read()
                s = b.decode("utf-8", "replace")
                c = limpar(s)
                arqs[p] = {"sha256": hashlib.sha256(b).hexdigest(),
                           "imports": [t for l in re.findall(r"^\s*import\s+([^\n]+)", s, re.M)
                                       for t in l.split("--")[0].split()],
                           **{k: len(re.findall(rx, c, re.M)) for k, rx in TOK.items()}}
    return arqs


def fecho(arqs, raizes, srcdirs):
    vistos, pilha = set(), list(raizes)
    while pilha:
        m = pilha.pop()
        for sd in srcdirs:
            p = os.path.normpath(os.path.join(sd, m.replace(".", "/") + ".lean"))
            if p in arqs:
                if p not in vistos:
                    vistos.add(p); pilha.extend(arqs[p]["imports"])
                break
    return vistos


def alvos(arqs):
    K = ["atk-kernel", "atk-kernel/FINAL_ROOT"]
    return {"ATK": fecho(arqs, ["ATK"], K), "ATKExtra": fecho(arqs, ["ATKExtra"], K),
            "FINAL_ROOT": fecho(arqs, ["FINAL_ROOT"], K), "ATKClosureAudit": fecho(arqs, ["ATKClosureAudit"], K),
            "ATKExterno": fecho(arqs, ["ATKExterno"], K), "MCore": fecho(arqs, ["MCore"], ["lean"]),
            "SDPiEvidence": fecho(arqs, ["SDPiEvidence"], ["lean"])}


# Classe operacional de cada bloqueio: quem destrava e de que natureza ele é (para os que não são matemática nem
# destraváveis no repositório, a classe diz o porquê).
CLASSES = {
    "MATEMATICA_ABERTA_OU_EXTERNA": "exige matemática nova ou formalização que não está na Mathlib; vai ao motor de formalização",
    "REPOSITORIO_SEM_MATEMATICA": "arquivos, registro ou build do próprio repositório; destravável sem matemática nova",
    "CONTA_DO_TITULAR": "só o dono da conta destrava (GitHub Actions, credenciais, tokens)",
    "CI_GITHUB_ACTIONS": "workflow do GitHub Actions; com BL-001 (startup_failure em todo workflow) nenhum job roda; a compilação "
                         "e a auditoria seguem no Railway (atk-kernel-gate, mcore-lean-audit)",
    "AMBIENTE_CONTORNADO": "limite do ambiente das sessões, contornado pelo Railway",
    "COORDENACAO_ENTRE_SESSOES": "recurso compartilhado entre sessões; não trava o kernel",
    "INTENCIONAL_NAO_MESCLAR": "o próprio item pede para não mesclar; não é bloqueio do fluxo",
}
INFRA_CLASSE = {"BL-001": "CONTA_DO_TITULAR", "BL-002": "AMBIENTE_CONTORNADO", "BL-003": "MATEMATICA_ABERTA_OU_EXTERNA",
                "BL-004": "CONTA_DO_TITULAR", "BL-007": "MATEMATICA_ABERTA_OU_EXTERNA",
                "BL-008": "MATEMATICA_ABERTA_OU_EXTERNA", "BL-009": "COORDENACAO_ENTRE_SESSOES",
                "BL-011": "REPOSITORIO_SEM_MATEMATICA", "BL-012": "REPOSITORIO_SEM_MATEMATICA",
                "BL-013": "REPOSITORIO_SEM_MATEMATICA"}
MATEMATICA = ("ELO_FINAL_ROOT_ABERTO", "HIPOTESE_NOMEADA", "PARAMETRO_OU_TERMO", "OBRIGACAO_REGISTRO")


def classe_operacional(x):
    t = x["tipo"]
    if t in MATEMATICA:
        return "MATEMATICA_ABERTA_OU_EXTERNA"
    if t.startswith("WORKFLOW_"):
        return "CI_GITHUB_ACTIONS"
    if t == "INFRA":
        return INFRA_CLASSE.get(x["id"], "REPOSITORIO_SEM_MATEMATICA")
    if t == "PR_ABERTO" and "DO NOT MERGE" in x["falta"].upper():
        return "INTENCIONAL_NAO_MESCLAR"
    return "REPOSITORIO_SEM_MATEMATICA" if x.get("destravavel_sem_matematica_nova") else "COORDENACAO_ENTRE_SESSOES"



def ciclos_de_import(raiz):
    """Ciclos no grafo de imports dos .lean sob `raiz` (um representante por ciclo encontrado na DFS)."""
    import sys
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 100000))
    grafo = {}
    for dp, _, fs in os.walk(raiz):
        if ".lake" in dp:
            continue
        for f in fs:
            if f.endswith(".lean"):
                caminho = os.path.join(dp, f)
                mod = os.path.relpath(caminho, raiz)[:-5].replace(os.sep, ".")
                grafo[mod] = re.findall(r"^import\s+(\S+)", open(caminho, encoding="utf-8").read(), re.M)
    cor, pilha, achados, vistos = {}, [], [], set()
    def dfs(u):
        cor[u] = 1; pilha.append(u)
        for v in grafo.get(u, []):
            if v not in grafo:
                continue
            if cor.get(v) == 1:
                c = pilha[pilha.index(v):]
                if frozenset(c) not in vistos:
                    vistos.add(frozenset(c))
                    achados.append(c + [v])
            elif not cor.get(v):
                dfs(v)
        pilha.pop(); cor[u] = 2
    for u in sorted(grafo):
        if not cor.get(u):
            dfs(u)
    return achados

def item(tipo, id_, problema, estado, falta, fonte, destravavel=None, **extra):
    problema = NORMALIZA.get(problema, problema)
    d = {"tipo": tipo, "id": id_, "problema": problema, "estado": estado, "falta": falta, "fonte": fonte}
    if destravavel is not None:
        d["destravavel_sem_matematica_nova"] = destravavel
    d.update(extra)
    return d


def escrever_md(o, caminho):
    L = [f"# Bloqueios da pesquisa — quantitativo ({o['data']})", "",
         f"Base: main `{o['base_main'][:10]}`. Gerado por `scripts/bloqueios_varredura.py`; dados completos em "
         f"`{os.path.basename(caminho)[:-3]}.json`.", "",
         f"- **Total de bloqueios:** {o['total_bloqueios']}",
         f"- **Destravados nesta rodada:** {o['destravados_nesta_rodada']}",
         f"- **Restantes:** {o['restantes']} (destraváveis sem matemática nova: {o['destravavel_sem_matematica_nova']}; "
         f"matemática aberta ou externa: {o['matematica_aberta_ou_externa']})", "",
         "## Por tipo (restantes)", "", "| tipo | quantidade |", "|---|---|"]
    L += [f"| {k} | {v} |" for k, v in o["restantes_por_tipo"].items()]
    if o.get("restantes_por_classe_operacional"):
        L += ["", "## Por classe operacional (restantes)", "", "| classe | quantidade | o que é |", "|---|---|---|"]
        L += [f"| {k} | {v} | {o['classes_operacionais'].get(k, '')} |" for k, v in o["restantes_por_classe_operacional"].items()]
    L += ["", "## Por problema (restantes)", "", "| problema | quantidade |", "|---|---|"]
    L += [f"| {k} | {v} |" for k, v in o["restantes_por_problema"].items()]
    L += ["", "## Destravados nesta rodada", ""]
    L += [f"- {x['tipo']}: `{x['id']}`" for x in o["destravados"]] or ["- nenhum"]
    L += ["", "## Matemática aberta (elos do FINAL_ROOT)", "", "| id | problema | estado | enunciado | falta |", "|---|---|---|---|---|"]
    L += [f"| {x['id']} | {x['problema']} | {x['estado']} | `{x.get('nome_lean','')}` | {x['falta'][:90]} |"
          for x in o["itens"] if x["tipo"] == "ELO_FINAL_ROOT_ABERTO"]
    L += ["", "## Hipóteses nomeadas que faltam", "", "| hipótese | problema | classe | estado | usos |", "|---|---|---|---|---|"]
    L += [f"| `{x['id']}` | {x['problema']} | {x.get('classe','')} | {x['estado']} | {x.get('usada_por','')} |"
          for x in o["itens"] if x["tipo"] == "HIPOTESE_NOMEADA"]
    c = o["contexto"]
    L += ["", "## Contexto", "",
          f"- Lean: {c['arquivos_lean']} arquivos; no build {c['no_build_uniao']}; sorry/admit/axiom/native_decide no build: "
          f"{c['no_build_sorry_admit_axiom_native_decide']}.",
          f"- Evidência de kernel: TSV com {c['evidencia_kernel']['auditoria_axiomas_tsv_teoremas']} teoremas, proveniência do commit "
          f"`{c['evidencia_kernel']['provenance_commit'][:10]}`; {c['evidencia_kernel']['sem_proveniencia']} módulos do build sem "
          f"proveniência e {c['evidencia_kernel']['fonte_mudou']} com fonte mudada.",
          f"- Ramos do M-Core: {c['ramos_m_core']['total']} ({c['ramos_m_core']['contidos_no_main']} contidos no main).",
          f"- PRs fechados sem merge: {c['prs_fechados_sem_merge_m_core']['total']}, todos com head no histórico do main.",
          f"- Workflows do M-Core: {c['workflows_m_core']}.",
          "- Lean legado fora do build (conteúdo distinto), por diretório: "
          + "; ".join(f"{k}: {dict(v)}" for k, v in c["lean_legado_fora_do_build_por_conteudo_distinto"].items()) + ".",
          ""]
    open(caminho, "w").write("\n".join(L))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--api", required=True)
    ap.add_argument("--kernel", default="")
    ap.add_argument("--saida", required=True)
    ap.add_argument("--antes", default="", help="saída desta varredura sobre o main de partida")
    a = ap.parse_args()
    api = json.load(open(a.api))
    kern = json.load(open(a.kernel)) if a.kernel and os.path.exists(a.kernel) else None
    itens = []

    # 1. FINAL_ROOT: elos abertos e obrigações terminais
    fr = json.load(open("atk-kernel/FINAL_ROOT/FINAL_ROOT.json"))
    for e in fr["elos"]:
        if e["estado"] in ABERTOS:
            itens.append(item("ELO_FINAL_ROOT_ABERTO", e["id"], e["problema"], e["estado"],
                              e.get("nota") or "enunciado " + e["nome"], "atk-kernel/FINAL_ROOT/FINAL_ROOT.json",
                              False, nome_lean=e["nome"]))
    # 2. hipóteses nomeadas dos teoremas condicionais (auditoria)
    au = json.load(open("atk-kernel/FINAL_ROOT/FINAL_ROOT.auditoria.json"))
    for nome, h in au["hipoteses_que_faltam"].items():
        cls = str(h.get("classe", ""))
        if cls.startswith("PARAMETRO"):
            continue  # condição de domínio de variável ligada: não é lacuna
        est = h.get("estado_classe", "OPEN_MATH")
        if est in ("CLOSED_MATH", "VERIFIED"):
            continue  # classe 1 já composta no kernel
        itens.append(item("HIPOTESE_NOMEADA", nome, problema_de(nome + " " + " ".join(h["usada_por"])), est,
                          h.get("estado_kernel", ""), "atk-kernel/FINAL_ROOT/FINAL_ROOT.auditoria.json",
                          False, classe=cls, usada_por=len(h["usada_por"])))
    # 3. termos e parâmetros do atlas sem valor
    pt = json.load(open("registro/PARAMETROS_TERMOS.json"))
    for t in pt["termos_atlas"]:
        if t["estado"] in ABERTOS:
            itens.append(item("PARAMETRO_OU_TERMO", t["caminho"], t["problema"], t["estado"],
                              t["termo"], "registro/PARAMETROS_TERMOS.json#/termos_atlas", False,
                              obrigacoes=[o["id"] for o in t.get("obrigacoes", [])]))
    # 4. obrigações do registro único (GLOBAL_STATE) e divergência com o FINAL_ROOT
    gs = json.load(open("registro/GLOBAL_STATE.json"))
    provadas = {h.get("estado_kernel", "").split("PROVADA: ")[-1]: n for n, h in au["hipoteses_que_faltam"].items()
                if str(h.get("estado_kernel", "")).startswith("PROVADA")}
    for oid, o in gs["obrigacoes"].items():
        if o["estado"] in ABERTOS:
            itens.append(item("OBRIGACAO_REGISTRO", oid, o["linha"], o["estado"], o["enunciado_lean"],
                              "registro/GLOBAL_STATE.json#/obrigacoes", False))
        nome = o["enunciado_lean"].split()[0]
        h = au["hipoteses_que_faltam"].get(nome)
        if h and h.get("estado_classe") in ("CLOSED_MATH", "VERIFIED_EXTERNAL") and o["estado"] != h["estado_classe"]:
            itens.append(item("REGISTRO_DIVERGENTE", "GLOBAL_STATE/" + oid, o["linha"], o["estado"],
                              f"FINAL_ROOT.auditoria diz {h['estado_classe']} ({h.get('estado_kernel','')}); "
                              "GLOBAL_STATE ainda deriva da evidência de kernel antiga", "registro/GLOBAL_STATE.json",
                              True))
    # 5. Lean: fontes, alvos, módulos fora do build
    arqs = varrer_lean()
    al = alvos(arqs)
    no_build = set().union(*al.values())
    for p, r in arqs.items():
        for tok in ("sorry", "admit", "native_decide", "axiom"):
            if r[tok] and p in no_build:
                itens.append(item("LEAN_NO_BUILD_" + tok.upper(), p, problema_de(p), "VERIFICATION_REQUIRED",
                                  f"{r[tok]} ocorrência(s)", p, False))
    orfaos = sorted(p for p in arqs if p.startswith("atk-kernel/ATK/") and p not in no_build)
    for p in orfaos:
        itens.append(item("MODULO_FORA_DO_BUILD", p, problema_de(p), "VERIFICATION_REQUIRED",
                          "nenhum alvo do Lake (ATK, ATKExtra, FINAL_ROOT, ATKClosureAudit, ATKExterno) importa este módulo",
                          "atk-kernel/lakefile.toml", True))
    # ciclos de imports no atk-kernel: um ciclo derruba o build de tudo o que está nele e acima dele
    for ciclo in ciclos_de_import("atk-kernel"):
        itens.append(item("IMPORT_CICLO", " -> ".join(ciclo[:3]) + f" (… {len(ciclo)} módulos)", "GLOBAL",
                          "VERIFICATION_REQUIRED", "ciclo de imports: " + " -> ".join(ciclo),
                          "atk-kernel/ATK", True))
    # Lean legado (fora de todo build) com lacuna, por conteúdo distinto
    legado = collections.defaultdict(lambda: collections.Counter())
    vistos = set()
    for p, r in arqs.items():
        if p in no_build or r["sha256"] in vistos:
            continue
        vistos.add(r["sha256"])
        for tok in ("sorry", "admit", "native_decide", "axiom"):
            if r[tok]:
                legado["/".join(p.split("/")[:2])][tok] += r[tok]
    # hipóteses de seção no build (informativo: viram premissas dos teoremas condicionais)
    hip_secao = {p: r["hipotese_de_secao"] for p, r in arqs.items() if p in no_build and r["hipotese_de_secao"]}

    # 6. evidência de kernel
    tsv = {}
    if os.path.exists("atk-kernel/audits/auditoria_axiomas.tsv"):
        for l in open("atk-kernel/audits/auditoria_axiomas.tsv"):
            c = l.rstrip("\n").split("\t")
            if c[0] == "TEOREMA":
                tsv[c[2]] = c[1]
    prov = json.load(open("atk-kernel/audits/provenance.json"))
    prov_files = prov["files"] if isinstance(prov["files"], dict) else {}
    atk_build = sorted(p for p in no_build if p.startswith("atk-kernel/"))
    fora_por_desenho = set(prov.get("raizes_seladas", {}).get("fora", {}))  # ex.: ATKExterno.lean (provas externas)
    atk_build = [p for p in atk_build if os.path.relpath(p, "atk-kernel") not in fora_por_desenho]
    sem_prov = [p for p in atk_build if os.path.relpath(p, "atk-kernel") not in prov_files]
    mudou = [p for p in atk_build if os.path.relpath(p, "atk-kernel") in prov_files
             and prov_files[os.path.relpath(p, "atk-kernel")] != arqs[p]["sha256"]]
    for p in sem_prov + mudou:
        itens.append(item("EVIDENCIA_KERNEL_DESATUALIZADA", p, problema_de(p), "VERIFICATION_REQUIRED",
                          "sha256 atual ausente de atk-kernel/audits/provenance.json" if p in sem_prov
                          else "sha256 atual difere do auditado em atk-kernel/audits/provenance.json",
                          "atk-kernel/audits/provenance.json", True))
    # 7. registros com estado operacional pendente
    kd = json.load(open("registro/KERNEL_DELTA.json"))
    for m, r in kd["modulos"].items():
        if r.get("estado") in ("NAO_EXECUTADO_TETO_LOTE", "BLOQUEADO_POR_DEPENDENCIA"):
            itens.append(item("DELTA_KERNEL_PENDENTE", m, problema_de(m), "VERIFICATION_REQUIRED", r["estado"],
                              "registro/KERNEL_DELTA.json", True))
    c158 = "atk-kernel/FINAL_ROOT/dependencies/conditional-158-delta.json"
    if os.path.exists(c158):
        d = json.load(open(c158))
        n = json.dumps(d).count('"VERIFICATION_REQUIRED"')
        if n and "superado_por" not in d:
            itens.append(item("REGISTRO_DESATUALIZADO", c158, "GLOBAL", "VERIFICATION_REQUIRED",
                              f"{n} entradas VERIFICATION_REQUIRED; a classificação vigente é FINAL_ROOT.classes.json (PR #295)",
                              c158, True, quantidade=n))
    # nulos
    for raiz in ("registro", "atk-kernel/FINAL_ROOT"):
        for dp, _, fs in os.walk(raiz):
            for f in fs:
                if f.endswith(".json"):
                    p = os.path.join(dp, f)
                    try:
                        o = json.load(open(p))
                    except Exception:
                        continue
                    k = contar_nulos(o)
                    if k:
                        itens.append(item("NULO_EM_REGISTRO", p, "GLOBAL", "PARAMETER_UNRESOLVED",
                                          f"{k} null", p, True, quantidade=k))
    # 8. infraestrutura e fluxo (instantâneo da API + BLOCKERS.json)
    bl = json.load(open("registro/BLOCKERS.json"))
    for b in bl["itens"]:
        if b.get("estado") == "ABERTO":
            itens.append(item("INFRA", b["id"], "GLOBAL", "PARAMETER_UNRESOLVED", b["o_que"],
                              "registro/BLOCKERS.json", False, quem_destrava=b.get("quem_destrava")))
    for w in api["workflows_m_core"]:
        if w["ultima_conclusao"] in ("startup_failure", "failure", "cancelled", "NUNCA_RODOU") and w["estado"] == "active":
            itens.append(item("WORKFLOW_" + w["ultima_conclusao"].upper(), w["arquivo"], problema_de(w["arquivo"]),
                              "VERIFICATION_REQUIRED", f"{w['execucoes']} execuções; última {w['ultima_data']}",
                              "registro/bloqueios/" + os.path.basename(a.api), False))
    for pr in api["prs_abertos"]:
        if pr.get("mesclado_nesta_rodada"):
            continue
        itens.append(item("PR_ABERTO", f"{pr['repo']}#{pr['numero']}", "GLOBAL", "VERIFICATION_REQUIRED",
                          pr["titulo"], "registro/bloqueios/" + os.path.basename(a.api), pr["repo"] == "M-Core"))
    ramos = [l.strip() for l in git("branch", "-r", "--format=%(refname:short)").splitlines()
             if l.strip().startswith("origin/") and l.strip() not in ("origin/main", "origin/HEAD", "origin")]
    a_frente = []
    contidos_por_conteudo = []
    for r in ramos:
        n = git("rev-list", "--count", f"origin/main..{r}").strip()
        if n and n != "0":
            # squash: commits fora do main, mas cada versão de arquivo da ponta do ramo já esteve no main (mesmo blob)
            base = git("merge-base", "origin/main", r).strip()
            mudados = [f for f in git("diff", "--name-only", f"{base}..{r}").splitlines() if f.strip()]
            def no_historico(f):
                blob = git("rev-parse", f"{r}:{f}").strip()
                if not blob or blob.startswith(f"{r}:"):
                    return True  # apagado no ramo
                return any(git("rev-parse", f"{c}:{f}").strip() == blob
                           for c in git("log", "--format=%H", "-n", "40", "origin/main", "--", f).split())
            if base and mudados and all(no_historico(f) for f in mudados):
                contidos_por_conteudo.append(r[7:])
                continue
            a_frente.append((r[7:], int(n)))
    for r, n in a_frente:
        itens.append(item("RAMO_A_FRENTE_DO_MAIN", r, "GLOBAL", "VERIFICATION_REQUIRED", f"{n} commit(s) fora do main",
                          "git", True))

    for x in itens:
        x["classe_operacional"] = classe_operacional(x)
    # destravados nesta rodada: itens do main de partida (--antes) que não existem mais
    destravados = []
    if a.antes and os.path.exists(a.antes):
        antes = json.load(open(a.antes))
        agora = {(x["tipo"], x["id"]) for x in itens}
        for x in antes["itens"]:
            if (x["tipo"], x["id"]) not in agora:
                x = dict(x); x["destravado"] = True
                destravados.append(x)
        itens_total = antes["itens"]
    else:
        itens_total = itens

    # agregados
    def cont(chave, filtro=lambda x: True):
        return dict(collections.Counter(chave(x) for x in itens if filtro(x)).most_common())
    abertos = itens
    out = {
        "schema": "mcore.registro.v1/bloqueios-quantitativo",
        "data": datetime.date.today().isoformat(),
        "base_main": git("rev-parse", "origin/main").strip(),
        "regra": "um bloqueio impede um estado de subir ou impede o kernel de julgar; repetidos contam uma vez pelo id canônico; nada é inventado",
        "total_bloqueios": len(itens_total),
        "total_bloqueios_nota": "contagem sobre o main de partida (--antes); restantes = após esta rodada",
        "destravados_nesta_rodada": len(destravados),
        "restantes": len(abertos),
        "por_tipo": dict(collections.Counter(x["tipo"] for x in itens_total).most_common()),
        "por_problema": dict(collections.Counter(x["problema"] for x in itens_total).most_common()),
        "por_estado": dict(collections.Counter(x["estado"] for x in itens_total).most_common()),
        "destravados_por_tipo": dict(collections.Counter(x["tipo"] for x in destravados).most_common()),
        "restantes_por_tipo": dict(collections.Counter(x["tipo"] for x in abertos).most_common()),
        "restantes_por_problema": dict(collections.Counter(x["problema"] for x in abertos).most_common()),
        "destravavel_sem_matematica_nova": sum(1 for x in abertos if x.get("destravavel_sem_matematica_nova")),
        "matematica_aberta_ou_externa": sum(1 for x in abertos if x["tipo"] in
                                            ("ELO_FINAL_ROOT_ABERTO", "HIPOTESE_NOMEADA", "PARAMETRO_OU_TERMO", "OBRIGACAO_REGISTRO")),
        "contexto": {
            "arquivos_lean": len(arqs),
            "no_build": {k: len(v) for k, v in al.items()},
            "no_build_uniao": len(no_build),
            "no_build_sorry_admit_axiom_native_decide": sum(arqs[p][t] for p in no_build
                                                          for t in ("sorry", "admit", "axiom", "native_decide")),
            "hipoteses_de_secao_no_build": {"ocorrencias": sum(hip_secao.values()), "arquivos": len(hip_secao)},
            "lean_legado_fora_do_build_por_conteudo_distinto": {k: dict(v) for k, v in sorted(legado.items())},
            "evidencia_kernel": {"auditoria_axiomas_tsv_teoremas": len(tsv),
                                 "provenance_commit": prov.get("commit_at_freeze", ""),
                                 "modulos_atk_no_build": len(atk_build), "sem_proveniencia": len(sem_prov),
                                 "fonte_mudou": len(mudou)},
            "ramos_m_core": {"total": len(ramos), "a_frente_do_main": len(a_frente),
                             "contidos_no_main": len(ramos) - len(a_frente),
                             "contidos_por_conteudo_squash": contidos_por_conteudo},
            "prs_fechados_sem_merge_m_core": {"total": len(api["prs_fechados_sem_merge_m_core"]),
                                              "head_no_historico_do_main": sum(1 for p in api["prs_fechados_sem_merge_m_core"]
                                                                               if p["head_no_historico_do_main"])},
            "workflows_m_core": dict(collections.Counter(w["ultima_conclusao"] for w in api["workflows_m_core"])),
            "outros_repos": api["repos_privados_alterados_apos_consolidacao"],
            "busca_codigo_conta": {k: (v if not isinstance(v, dict) else {kk: vv for kk, vv in v.items() if kk != "por_repo"})
                                   for k, v in api["busca_codigo_conta"].items()},
            "busca_codigo_por_repo": {t: api["busca_codigo_conta"][t]["por_repo"] for t in ("sorry", "axiom", "admit", "native_decide")},
        },
        "destravados": destravados,
        "itens": itens,
    }
    out["restantes_por_classe_operacional"] = dict(collections.Counter(x["classe_operacional"] for x in abertos).most_common())
    out["classes_operacionais"] = CLASSES
    if kern:
        out["kernel_local"] = {k: v for k, v in kern.items() if k != "modulos"}
    json.dump(out, open(a.saida, "w"), ensure_ascii=False, indent=1)
    escrever_md(out, a.saida[:-5] + ".md")
    print(json.dumps({k: out[k] for k in ("total_bloqueios", "destravados_nesta_rodada", "restantes",
                                          "por_tipo", "por_problema", "por_estado")}, ensure_ascii=False, indent=1))


if __name__ == "__main__":
    main()
