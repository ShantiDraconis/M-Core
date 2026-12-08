#!/usr/bin/env python3
"""Equipe de agentes MCNF. Todos são auditores/organizadores; NENHUM prova ou declara matemática.

Autoridade matemática: só o kernel (lake build + auditoria_axiomas.tsv). Cada agente escreve apenas em
mcnf/equipe/. Os que agem sobre ATK/ (fechador, materializador) só agem com Lean disponível e com
prova fornecida pelo usuário em mcnf/candidatos/<Linha>.prova; sem isso são no-op declarado.
Uso (de atk-kernel/):  python3 -I mcnf/agentes_equipe.py [--autorizado-publicar]
"""
import glob, json, os, re, shutil, subprocess, sys, importlib.util
AQUI = os.path.dirname(os.path.abspath(__file__)); RAIZ = os.path.dirname(AQUI); OUT = os.path.join(AQUI, "equipe")
os.makedirs(OUT, exist_ok=True)

def J(nome): return json.load(open(os.path.join(AQUI, nome), encoding="utf-8"))
def salvar(nome, obj):
    p = os.path.join(OUT, nome)
    open(p, "w", encoding="utf-8").write(obj if isinstance(obj, str) else json.dumps(obj, ensure_ascii=False, indent=1))
def tsv():
    t = {}
    for l in open(os.path.join(RAIZ, "audits/auditoria_axiomas.tsv"), encoding="utf-8"):
        p = l.rstrip("\n").split("\t")
        if len(p) >= 4 and p[0] == "TEOREMA": t[p[2]] = p[1]
    return t
LEAN = bool(shutil.which("lake"))

def jornal(rel):
    linhas = ["# Jornal MCNF — 2026-12-08", ""] + [f'- {l["linha"]}: {l["declaracao"]}, falta {l["distancia"]}' for l in rel["linhas"]]
    linhas += ["", f'CLOSED_MATH={rel["CLOSED_MATH"]} FINAL_ROOT={rel["FINAL_ROOT"]} lake={LEAN}']
    salvar("jornal.md", "\n".join(linhas) + "\n"); return "jornal.md"

def revisor_de_pares():
    """Procura nos .md de mcnf/ afirmações de fechamento sem respaldo no TSV."""
    achados = []
    pad = re.compile(r"(CLOSED_MATH\s*=\s*true|\bresolvid[oa]\b|\bproved\b.*\bRH\b|Certificado\b)", re.I)
    for f in glob.glob(os.path.join(AQUI, "*.md")):
        for i, l in enumerate(open(f, encoding="utf-8"), 1):
            if pad.search(l) and not re.search(r"não|nunca|só se|exige|Unresolved|false|se |sem ", l, re.I):
                achados.append({"arquivo": os.path.relpath(f, RAIZ), "linha": i, "texto": l.strip()[:120]})
    salvar("revisao_pares.json", {"afirmacoes_suspeitas": achados, "criterio": "alegação de fechamento sem negação/condição na linha"}); return len(achados)

def formalizador_de_lacunas():
    pl = J("plano_provador.json"); lac = {k: [x for x in v if "placeholder" in x] for k, v in pl["linhas"].items()}
    salvar("lacunas.json", lac); return {k: len(v) for k, v in lac.items()}

def propositor_de_fechamento():
    reg = J("registro_calculado.json"); prox = {"modeloIncompleto": "fechar a ligação (L3/L5/L4) antes do produtor",
        "ponteAberta": "fechar a ponte aberta (ex.: B2 de Beal)", "produtorPendente": "produzir a prova do produtor",
        "operacaoIndefinida": "definir a operação/enunciado", "provado": "rodar o auditor"}
    p = {l["id"]: {"obstrucao": l["obstrucao"], "proxima_acao": prox.get(l["obstrucao"], "?")} for l in reg["linhas"]}
    salvar("propostas_fechamento.json", p); return p

def organizador_de_produtores():
    g = json.load(open(os.path.join(RAIZ, "scripts/terminal_gates.json"), encoding="utf-8"))["lines"]
    t = tsv(); tab = {l["id"]: {"produtor": l["producer"], "equivalencia": l.get("producer_equivalence"),
        "equivalencia_no_tsv": t.get(l.get("producer_equivalence") or "", None), "obrigacoes": l.get("obligations")} for l in g}
    salvar("produtores.json", tab); return len(tab)

def agente_de_pontes():
    o = json.load(open(os.path.join(RAIZ, "scripts/obligations.json"), encoding="utf-8")); rows = o if isinstance(o, list) else o.get("obligations", [])
    pontes = {r["id"]: r.get("status") for r in rows if isinstance(r, dict) and str(r.get("id", "")).startswith("B")}
    salvar("pontes.json", {"pontes": pontes, "certificada_somente_se": "status PROVADA_NO_KERNEL/CLOSED e teorema no TSV com OK"}); return pontes

def veia_nova_matematica():
    """Minera lemas JÁ existentes no kernel por palavra-chave. Não inventa lema."""
    chaves = {"RH": ["residualSq", "DN", "rho", "chi"], "NS": ["Enstrophy", "enstrophy"], "PNP": ["SAT", "cookLevin"], "Beal": ["Beal", "ExclusaoResidual"]}
    t = tsv(); res = {}
    for linha, ks in chaves.items():
        achados = sorted({n for n, s in t.items() if s == "OK" and any(k in n for k in ks)})
        res[linha] = {"chaves": ks, "lemas_existentes_ok": achados[:40], "total": len(achados)}
    salvar("mineracao_existente.json", res); return {k: v["total"] for k, v in res.items()}

def resolvedor_registrado():
    """Não existe agente que 'já resolveu' os problemas. Este só reporta o que o kernel certifica de produtor."""
    reg = J("relatorio_agente.json"); r = [l["linha"] for l in reg["linhas"] if l["declaracao"] == "Certificado"]
    salvar("resolvidos.json", {"linhas_com_produtor_certificado": r, "nota": "vazio = nenhum problema resolvido neste registro"}); return r

def fechador_e_materializador():
    """Só age com Lean e prova do usuário em mcnf/candidatos/<Linha>.prova; instala via instalar_portao.py (que recusa sorry/axiom/placeholder)."""
    ac = {}
    for linha in ["RH", "Beal", "NS", "PNP", "Hodge", "BSD", "YM"]:
        prova = os.path.join(AQUI, "candidatos", linha + ".prova")
        if not os.path.exists(prova): ac[linha] = "no-op: sem prova fornecida"; continue
        if not LEAN: ac[linha] = "no-op: sem Lean, não foi possível rodar o kernel"; continue
        r = subprocess.run([sys.executable, "scripts/instalar_portao.py", linha], cwd=RAIZ, capture_output=True, text=True)
        ac[linha] = "instalar_portao rc=%d" % r.returncode
    salvar("materializacao.json", ac); return ac

def publicador(autorizado):
    if not autorizado: salvar("publicacao.json", {"modo": "dry-run", "tag": "NÃO", "doi": "NÃO", "nota": "publicar exige --autorizado-publicar"}); return "dry-run"
    salvar("publicacao.json", {"modo": "autorizado", "tag": "NÃO criada por este agente", "doi": "NÃO"}); return "autorizado (sem tag/DOI)"

def coordenador(autorizado):
    for a in ("agente_provador.py", "agente_mcnf.py", "agente_juiz.py"):
        subprocess.run([sys.executable, "-I", os.path.join(AQUI, a)], capture_output=True, cwd=RAIZ)
    rel = J("relatorio_agente.json")
    r = {"jornal": jornal(rel), "revisor_de_pares": revisor_de_pares(), "formalizador_de_lacunas": formalizador_de_lacunas(),
         "propositor_de_fechamento": propositor_de_fechamento(), "organizador_de_produtores": organizador_de_produtores(),
         "pontes": agente_de_pontes(), "veia_nova_matematica": veia_nova_matematica(), "resolvedor_registrado": resolvedor_registrado(),
         "fechador_materializador": fechador_e_materializador(), "publicador": publicador(autorizado)}
    r["inexistentes_por_impossibilidade"] = {"agente_quantico": "não há hardware quântico; nenhum resultado seria verificável",
        "agente_que_ja_resolveu_os_problemas": "não existe: nenhum produtor está provado no kernel"}
    salvar("coordenador.json", r)
    print(json.dumps(r, ensure_ascii=False, indent=1)); return 0

if __name__ == "__main__":
    sys.exit(coordenador("--autorizado-publicar" in sys.argv))
