#!/usr/bin/env python3
"""Quatro agentes de estado a serviço do Shanti Draconis.

O nome de cada agente é o OBJETIVO dele, não o estado atual. Todo valor vem de
`scripts/universal_green.py` (o único juiz); nenhum agente escreve flag, portão ou certificado.

Uso (a partir de atk-kernel/):
  python3 mcnf/agentes_raiz.py                      # os quatro, em ordem
  python3 mcnf/agentes_raiz.py ficha                # características e ações
  python3 mcnf/agentes_raiz.py plano|portoes|obrigacoes|fechamento
  python3 mcnf/agentes_raiz.py verificar ARQ LINHA  # pré-checagem de um candidato a portão
  python3 mcnf/agentes_raiz.py executar RH          # compila e instala (exige `lake`)
"""
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import universal_green as ug  # noqa: E402

PROVADAS = ("CLOSED", "PROVADA_NO_KERNEL")

FICHAS = {
    "FINAL_ROOT_TRUE": {
        "papel": "planejador da raiz",
        "caracteristicas": ["ordena as linhas pelo que falta de fato: compilar < formalizar < provar",
                            "entre linhas com produtor aberto, desempata pelo número de pontes e ligações (não mede dificuldade)"],
        "acoes": ["plano: próxima ação por linha", "executar RH: compila e chama instalar_portao.py"],
        "entrega_ao_shanti": "fila de trabalho ordenada, com especialista indicado",
        "nunca": "escreve FINAL_ROOT (é o SHA-256 calculado pelo auditor)",
    },
    "FINAL_ROOT_GREEN": {
        "papel": "juiz dos portões",
        "caracteristicas": ["chama universal_green.compute", "avalia presença, compilação, enunciado literal, "
                            "axiomas, sorry/admit/axiom, tipo oficial e ligação"],
        "acoes": ["portoes: primeira condição que reprova cada linha", "verificar ARQ LINHA: pré-checagem textual"],
        "entrega_ao_shanti": "motivo exato da reprovação de cada linha",
        "nunca": "acende linha sem o veredito do auditor",
    },
    "OPEN_MATH_FALSE": {
        "papel": "rastreador de obrigações",
        "caracteristicas": ["lê scripts/obligations.json", "separa produtor (matemática), ponte (formalização) e ligação (modelo)"],
        "acoes": ["obrigacoes: enunciado Lean exato de cada item aberto"],
        "entrega_ao_shanti": "alvos de demonstração com nome, tipo e referência",
        "nunca": "marca obrigação como CLOSED",
    },
    "CLOSED_MATH_TRUE": {
        "papel": "verificador da composição final",
        "caracteristicas": ["exige as sete linhas provadas e o portão ATK.ClosedMathGate.closed_math",
                            "alerta onde o auditor não confere a definição de modeloGenuino"],
        "acoes": ["fechamento: o que impede o teorema final"],
        "entrega_ao_shanti": "lista de impedimentos e de riscos de fechamento falso",
        "nunca": "declara CLOSED_MATH por composição condicional",
    },
}
ESPECIALISTA = {"RH": "formalizador", "Beal": "aritmética", "NS": "equações diferenciais",
                "PNP": "complexidade", "Hodge": "geometria", "BSD": "aritmética", "YM": "física matemática"}


def ler():
    gates = json.load(open(os.path.join(ROOT, "scripts", "terminal_gates.json"), encoding="utf-8"))
    obl = {o["id"]: o for o in json.load(open(os.path.join(ROOT, "scripts", "obligations.json"),
                                               encoding="utf-8"))["obligations"]}
    return gates, obl, ug.compute(ROOT)


def abertos(linha):
    """(produtores, pontes, ligações) ainda abertos de uma linha do auditor."""
    p = [o["id"] for o in linha["obligations"] if o["status"] != "CLOSED"]
    b = [x["id"] for x in linha["bridges"] if x["status"] not in PROVADAS]
    lg = linha["linking"]
    return p, b, ([lg["id"]] if lg and lg["status"] != "CLOSED" else [])


def plano(gates, obl, res):
    fila = []
    for ln in res["lines"]:
        p, b, lg = abertos(ln)
        if ln["green"]:
            nivel, acao = 0, "verde"
        elif ln["gate"]["present"]:
            nivel, acao = 1, f"compilar e instalar o portão {ln['gate']['file']}"
        else:
            nivel = 2 + len(b) + len(lg)
            falta = [f"provar {', '.join(p)}"] if p else []
            falta += [f"formalizar {', '.join(b)}"] if b else []
            falta += [f"construir {', '.join(lg)}"] if lg else []
            acao = "; ".join(falta) or "escrever o portão"
        fila.append((nivel, ln["id"], ESPECIALISTA[ln["id"]], acao))
    return [{"linha": i, "especialista": e, "acao": a} for _, i, e, a in sorted(fila, key=lambda x: x[0])]


def portoes(gates, obl, res):
    return [{"linha": l["id"], "estado": l["estado"], "motivo": l["gate"]["reason"] or "ok"} for l in res["lines"]]


def obrigacoes(gates, obl, res):
    out = []
    for ln in res["lines"]:
        produtores, pontes, ligacoes = abertos(ln)
        for i in produtores + pontes + ligacoes:
            o = obl.get(i, {})
            item = {"linha": ln["id"], "id": i, "tipo": o.get("kind", "?"), "lean": o.get("lean", "?"),
                    "status": o.get("status", "?")}
            if i in produtores:
                item["produtor_do_portao"] = ln["producer"]
            out.append(item)
    return out


def fechamento(gates, obl, res):
    imp = [f"{l['id']}: {l['estado']}" for l in res["lines"] if not l["green"]]
    if not res["final_root_gate"]["ok"]:
        imp.append(f"{gates['final_root']['gate_theorem']}: {res['final_root_gate']['reason']}")
    riscos = [l["id"] for l in res["lines"] if l["linking"]]
    return {"CLOSED_MATH": res["summary"]["CLOSED_MATH"], "FINAL_ROOT": res["summary"]["FINAL_ROOT"],
            "impedimentos": imp,
            "risco": "o auditor não confere qual definição entra em modeloGenuino nas linhas " + ", ".join(riscos)}


def verificar(arquivo, linha):
    gates = ler()[0]
    e = next((l for l in gates["lines"] if l["id"] == linha), None)
    if e is None:
        raise SystemExit(f"linha desconhecida: {linha}")
    src = open(arquivo, encoding="utf-8").read()
    code = re.sub(r"--.*", "", re.sub(r"/-.*?-/", "", src, flags=re.S))
    nome = e["gate_theorem"].split(".")[-1]
    lit = re.search(r"theorem\s+" + re.escape(nome) + r"\s*:\s*" + re.escape(e["statement"]) + r"\s*:=", code)
    problemas = ug._flags(arquivo)
    problemas += sorted(set(re.findall(r"\b(?:PROVA|LIGACAO)_[A-Z0-9_]+\b", code)))
    if not lit:
        problemas.append(f"não declara `theorem {nome} : {e['statement']} :=`")
    return {"arquivo": arquivo, "linha": linha, "pre_checagem": "passou" if not problemas else "reprovou",
            "problemas": problemas, "certificado": False,
            "nota": "pré-checagem textual; só a compilação e o auditor certificam"}


def executar(linha):
    gate = os.path.join(ROOT, "ATK", "Terminal", linha + ".lean")
    if linha != "RH":
        return {"executado": False, "motivo": "só RH tem portão escrito (PR #203)"}
    if not os.path.exists(gate):
        return {"executado": False, "motivo": "ATK/Terminal/RH.lean ausente: faça checkout do PR #203"}
    if shutil.which("lake") is None:
        return {"executado": False, "motivo": "`lake` não encontrado nesta máquina"}
    passos = [["lake", "exe", "cache", "get"],
              ["lake", "build", "ATK.FinalRoot", "ATK.NecessidadeRH", "+Main"],
              [sys.executable, "scripts/instalar_portao.py", "RH"]]
    for cmd in passos:
        if subprocess.run(cmd, cwd=ROOT).returncode != 0:
            return {"executado": False, "motivo": "falhou: " + " ".join(cmd)}
    return {"executado": True, "nota": "portão instalado; o estado verde vem da auditoria completa seguinte"}


ACOES = {"plano": ("FINAL_ROOT_TRUE", plano), "portoes": ("FINAL_ROOT_GREEN", portoes),
         "obrigacoes": ("OPEN_MATH_FALSE", obrigacoes), "fechamento": ("CLOSED_MATH_TRUE", fechamento)}


def main(argv):
    cmd = argv[0] if argv else "todos"
    if cmd == "ficha":
        out = FICHAS
    elif cmd == "verificar" and len(argv) == 3:
        out = verificar(argv[1], argv[2])
    elif cmd == "executar" and len(argv) == 2:
        out = executar(argv[1])
    elif cmd == "todos" or cmd in ACOES:
        dados = ler()
        out = {ag: f(*dados) for k, (ag, f) in ACOES.items() if cmd in ("todos", k)}
    else:
        print(__doc__)
        return 1
    print(json.dumps(out, ensure_ascii=False, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
