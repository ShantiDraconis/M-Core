#!/usr/bin/env python3
"""Agente MCNF: auditor e minerador, NÃO provador. Verificador determinístico, sem LLM.

Uso (de dentro de atk-kernel/):  python3 -I mcnf/agente_mcnf.py [--teste]
Contrato: só marca 2 com evidência (arquivo, linha/teorema); nunca edita terminal_gates.json;
nunca declara Certificado sem prova compilada; sem Lean registra "não foi possível rodar o kernel".
Fica fora de ATK/ para não alterar o hash de fontes congelado.
Escreve: mcnf/relatorio_agente.json e mcnf/relatorio_agente.md
"""
import json, os, shutil, sys, io, contextlib, importlib.util

AQUI = os.path.dirname(os.path.abspath(__file__))
RAIZ = os.path.dirname(AQUI)

def carregar_modulo(nome, arq):
    sp = importlib.util.spec_from_file_location(nome, os.path.join(AQUI, arq))
    m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m); return m

# Ligação e fidelidade: teoremas que o contrato manda ler no TSV.
CERTIFICADOS_LIGACAO = {
    "NS": ["ATK.LigacaoNS.clayA_iff"],
    "PNP": ["ATK.ModeloPNP.fiel", "ATK.ModeloPNP.fielL2"],
    "RH": ["ATK.NecessidadeRH.rh_iff_DN"],
    "Beal": ["ATK.BealCompleto.beal_teorema_completo"],
    "BSD": ["ATK.BSDPortoes.clay_fiel", "ATK.BSDPortoes.full_iff"],
}
REGRAS_GERAIS = ["ATK.FinalRoot.verde_fiel_iff"]
PADRAO = {"propext", "Classical.choice", "Quot.sound"}

def ler_tsv():
    tsv = {}
    for l in open(os.path.join(RAIZ, "audits/auditoria_axiomas.tsv"), encoding="utf-8"):
        p = l.rstrip("\n").split("\t")
        if len(p) >= 4 and p[0] == "TEOREMA":
            tsv[p[2]] = (p[1], {a.strip() for a in p[3].strip("[]").split(",") if a.strip()})
    return tsv

def main(teste=False):
    J = carregar_modulo("julgar", "julgar.py")
    G = carregar_modulo("gerar_registro", "gerar_registro.py")
    with contextlib.redirect_stdout(io.StringIO()):   # 1+3: leitor e calculador = gerador
        G.main()
    reg = json.load(open(os.path.join(AQUI, "registro_calculado.json"), encoding="utf-8"))
    gates = {l["id"]: l for l in json.load(open(os.path.join(RAIZ, "scripts/terminal_gates.json"), encoding="utf-8"))["lines"]}
    tsv = ler_tsv()
    lake = shutil.which("lake")
    grafo = J.grafo_imports(RAIZ)
    ciclo = J.ciclo(grafo)
    saida = []
    for l in reg["linhas"]:
        g = gates[l["id"]]
        arq = os.path.join(RAIZ, g["gate_file"])
        existe = os.path.exists(arq)
        certs = {t: (tsv[t][0] if t in tsv else None, sorted(tsv[t][1]) if t in tsv else None)
                 for t in CERTIFICADOS_LIGACAO.get(l["id"], [])}
        ev = l["evidencia"]
        campos = {
            "Arquivo": {"portao": g["gate_file"], "existe": existe, "refutacao": g.get("refutation_gate_file"),
                        "refutacao_existe": os.path.exists(os.path.join(RAIZ, g.get("refutation_gate_file", "")))},
            "Definição": {"enunciado": g.get("statement_root"), "produtor": g.get("producer")},
            "Domínio": ev["dominio"],
            "Direção": {"prova": g["gate_theorem"], "refutação": g.get("refutation_gate_theorem")},
            "Limites": "não determinado pelo verificador",
            "Operações": "não determinado pelo verificador",
            "Condições de existência": ev["quantificadores"],
            "Relações": {"equivalência_do_produtor": g.get("producer_equivalence"), "certificados": certs},
            "Frequência": "não determinado pelo verificador",
            "Status Lean": {"lake_disponivel": bool(lake),
                            "compilacao": "não foi possível rodar o kernel" if not lake else "não executado nesta versão",
                            "portao_no_tsv": l["portao_no_tsv"], "axiomas_padrao": l["portao_axiomas_padrao"]},
            "Ligação M-Core": {"ligacao": l["ligacao"], "status": l["ligacao_status"], "faithful": l["faithful"]},
        }
        faltam = [k for k, v in l["vetor_proved"].items() if v != 2]
        saida.append({
            "linha": l["id"], "campos": campos, "vetor": l["vetor_proved"], "evidencia": ev,
            "distancia": l["distancia_proved"], "grafo_ciclo": ciclo, "faltam_para_declarar": faltam,
            "declaracao": "Certificado" if l["declara_certificado"] else "Unresolved",
            "causas": l["causas_nao_declara"],
        })
    todas = all(s["declaracao"] == "Certificado" for s in saida)
    regras = {t: (tsv[t][0] if t in tsv else None) for t in REGRAS_GERAIS}
    rel = {"agente": "auditor e minerador; não prova", "lake": bool(lake),
           "auditor_recalculou": False, "regras_gerais": regras, "linhas": saida,
           "UNIVERSAL_GREEN": False if not todas else None,
           "CLOSED_MATH": todas, "FINAL_ROOT": "verde" if todas else None,
           "minerador": "não ligado (passo 3 do plano); nada minerado entra no relatório"}
    json.dump(rel, open(os.path.join(AQUI, "relatorio_agente.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    md = ["# Relatório do agente MCNF", "", "Auditor determinístico; não prova nada. `lake` disponível: **%s**." % bool(lake), "",
          "| Linha | declaração | falta | exigências ≠ 2 |", "|---|---|---|---|"]
    for s in saida:
        md.append(f'| {s["linha"]} | {s["declaracao"]} | {s["distancia"]} | {", ".join(s["faltam_para_declarar"])} |')
    md += ["", f"UNIVERSAL_GREEN = **{rel['UNIVERSAL_GREEN']}** · CLOSED_MATH = **{rel['CLOSED_MATH']}** · FINAL_ROOT = **{rel['FINAL_ROOT']}**",
           f"Ciclo no grafo de imports de ATK: {ciclo}", "", "## Certificados de ligação/fidelidade no TSV", ""]
    for s in saida:
        for t, (st, ax) in s["campos"]["Relações"]["certificados"].items():
            md.append(f'- {s["linha"]}: `{t}` → {st} {ax}')
    open(os.path.join(AQUI, "relatorio_agente.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")
    print("\n".join(md))
    if teste:
        esp = {"RH": 17, "NS": 17, "PNP": 17, "Beal": 19, "Hodge": 23, "BSD": 23, "YM": 23}
        obt = {s["linha"]: s["distancia"] for s in saida}
        ok = (obt == esp and all(s["declaracao"] == "Unresolved" for s in saida)
              and rel["UNIVERSAL_GREEN"] is False and rel["CLOSED_MATH"] is False and rel["FINAL_ROOT"] is None)
        print("\nTESTE do estado atual:", "PASSOU" if ok else f"FALHOU esperado={esp} obtido={obt}")
        return 0 if ok else 1
    return 0

if __name__ == "__main__":
    sys.exit(main("--teste" in sys.argv))
