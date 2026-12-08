#!/usr/bin/env python3
"""Gera o registro das 7 linhas a partir dos arquivos do kernel. Nada é digitado.

Uso (de dentro de atk-kernel/):  python3 -I mcnf/gerar_registro.py
Lê:  scripts/terminal_gates.json, scripts/obligations.json, audits/auditoria_axiomas.tsv
Escreve: mcnf/registro_calculado.json e mcnf/registro_calculado.md
NÃO roda Lean: confia no TSV gravado pelo auditor. Se o TSV estiver velho, o registro herda isso.
"""
import json, os, re, sys

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PADRAO = {"propext", "Classical.choice", "Quot.sound"}
GRAU = {  # vocabulário do repositório -> grau (EstadoMultiforma.lean)
    "PROVADA_NO_KERNEL": 5, "CLOSED": 5,
    "PARTE_DO_POSTO_NO_KERNEL": 2, "PARCIAL_NO_MODELO_DO_LANE": 2,
    "OPEN_MATH": 1, "OPEN_BRIDGE": 1,
    "PUBLICADA_NAO_FORMALIZADA": 0, "NAO_EXISTE_NA_MATHLIB": 0, "SEM_PROVA_NO_KERNEL": 0,
}

def carregar():
    g = json.load(open(os.path.join(RAIZ, "scripts/terminal_gates.json"), encoding="utf-8"))
    o = json.load(open(os.path.join(RAIZ, "scripts/obligations.json"), encoding="utf-8"))
    rows = o if isinstance(o, list) else o.get("obligations", list(o.values()))
    obl = {r["id"]: r for r in rows if isinstance(r, dict) and "id" in r}
    tsv = {}
    for l in open(os.path.join(RAIZ, "audits/auditoria_axiomas.tsv"), encoding="utf-8"):
        p = l.rstrip("\n").split("\t")
        if len(p) >= 4 and p[0] == "TEOREMA":
            ax = {a.strip() for a in p[3].strip("[]").split(",") if a.strip()}
            tsv[p[2]] = (p[1], ax)
    return g, obl, tsv

def main():
    g, obl, tsv = carregar()
    linhas = []
    for ln in g["lines"]:
        gt = ln["gate_theorem"]
        st, ax = tsv.get(gt, (None, set()))
        arquivo = os.path.exists(os.path.join(RAIZ, ln["gate_file"]))
        gate_ok = st == "OK" and ax <= PADRAO and arquivo
        lig = ln.get("linking")
        lig_status = obl.get(lig, {}).get("status") if lig else None
        lig_ok = (lig is None) or lig_status == "CLOSED"
        faithful = bool(ln["faithful"])
        verde = gate_ok and (faithful or lig_ok)
        st_obl = {i: obl.get(i, {}).get("status") for i in ln.get("obligations", [])}
        graus = [GRAU.get(s, 0) for s in st_obl.values()] or [0]
        if lig: graus.append(GRAU.get(lig_status, 0))
        # --- níveis de admissão (mcnf/Admissao.lean) e obstrução, tudo calculado ---
        base = ln["gate_theorem"].rsplit(".", 1)[0]
        cond_nome = {"RH": "ATK.Conditional.Riemann.riemann_conditional", "Beal": "ATK.Conditional.Beal.beal_conditional",
                     "NS": "ATK.Conditional.NavierStokes.ns_conditional", "PNP": "ATK.Conditional.PvsNP.pvsnp_conditional",
                     "Hodge": "ATK.Conditional.Hodge.hodge_conditional", "BSD": "ATK.Conditional.BSD.bsd_conditional",
                     "YM": "ATK.Conditional.YangMills.ym_conditional"}.get(ln["id"])
        tipado = bool(ln.get("statement_root")) and cond_nome in tsv and tsv[cond_nome][0] == "OK"
        eq = ln.get("producer_equivalence")
        pontes = {b: obl.get(b, {}).get("status") for b in ln.get("bridges", [])}
        pontes_ok = all(GRAU.get(v, 0) == 5 for v in pontes.values()) if pontes else True
        ponte_eq = bool(eq) and eq in tsv and tsv[eq][0] == "OK"
        pontuado = tipado and ((ponte_eq) or (pontes_ok and (faithful or lig_ok)))
        nivel = ("certified" if verde else "proved" if gate_ok else "bridged" if pontuado
                 else "typed" if tipado else "registered")
        if verde or gate_ok: obstr = "provado"
        elif pontuado: obstr = "produtorPendente"
        elif not (faithful or lig_ok): obstr = "modeloIncompleto"
        elif not pontes_ok: obstr = "ponteAberta"
        else: obstr = "operacaoIndefinida"
        # --- vetor de exigências de Proved (mcnf/ProvadoClasse.lean): 0 nao, 1 desconhecido, 2 sim ---
        tem_arq = arquivo
        vet = {
            "enunciadoFixado": 2 if ln.get("statement_root") else 0,
            "semHipoteses": 2 if (tem_arq and st == "OK") else 0,
            "quantificadores": 1, "dominio": 1,
            "dependenciasProvadas": (2 if pontes_ok else 0),
            "semCircularidade": 1,
            "teoremaDeclarado": 2 if (tem_arq and st is not None) else 0,
            "compila": 2 if (tem_arq and st == "OK") else 0,
            "axiomasPadrao": 2 if (st is not None and ax <= PADRAO) else 0,
            "semSorryAxiom": 2 if (st is not None and "sorryAx" not in ax) else 0,
            "tipoOficial": 2 if gate_ok else 0,
            "ligacaoFechada": 2 if (faithful or lig_ok) else 0,
            "fidelidadeSemantica": 2 if (faithful or lig_ok) else 0,
            "auditorRecalculou": 0,
        }
        dist_prov = sum(2 - v for v in vet.values())
        # Numeric audit claim only, never a proof term. Legacy vector preserved.
        # The current generator reads a saved TSV, not a fresh kernel audit.
        falta_nao = [k for k, v in vet.items() if v == 0]
        falta_desconhecida = [k for k, v in vet.items() if v == 1]
        satisfeitas = [k for k, v in vet.items() if v == 2]
        prova_familia = {
            "schema": "MCNF-ProofFamilies-v1",
            "scope": "saved audit observations; no fresh certificate asserted",
            "family": "NotProved^staleAudit" if gate_ok else "NotProved^missingProof",
            "positive_proof_record": "candidate_requires_fresh_audit" if gate_ok else "not_established_in_record",
            "negative_proof_record": "not_evaluated",
            "coordinate_counts": {"no": len(falta_nao), "unknown": len(falta_desconhecida), "yes": len(satisfeitas)},
            "no": falta_nao, "unknown": falta_desconhecida, "yes": satisfeitas,
            "gap": [2-v for v in vet.values()],
            "math_gap": sum(2-v for v in list(vet.values())[:7]),
            "kernel_gap": sum(2-v for v in list(vet.values())[7:]),
            "vector_complete": dist_prov == 0,
            "fresh_certificate_issued": False,
            "legacy_warning": "old vector uses status declarations and saved TSV; type, hypothesis discharge and semantic fidelity need independent checks",
        }
        linhas.append({
            "vetor_proved": vet, "distancia_proved": dist_prov, "familia_prova": prova_familia,
            "nivel": nivel, "obstrucao": obstr, "pontes": pontes,
            "id": ln["id"], "faithful": faithful, "ligacao": lig, "ligacao_status": lig_status,
            "obrigacoes": st_obl, "portao_teorema": gt,
            "portao_no_tsv": st is not None, "portao_arquivo_existe": arquivo,
            "portao_axiomas_padrao": bool(st) and ax <= PADRAO,
            "grau_minimo": min(graus), "distancia_grau": 5 - min(graus), "verde": verde,
        })
    final = all(l["verde"] for l in linhas)
    out = {"fonte": "terminal_gates.json + obligations.json + auditoria_axiomas.tsv",
           "auditor_rodado": False, "linhas": linhas, "FINAL_ROOT_verde": final}
    json.dump(out, open(os.path.join(RAIZ, "mcnf/registro_calculado.json"), "w", encoding="utf-8"),
              ensure_ascii=False, indent=1)
    md = ["# Registro calculado das 7 linhas", "",
          "Gerado por `mcnf/gerar_registro.py`; nada digitado. Lê o TSV gravado, não roda Lean.", "",
          "| Linha | faithful | ligação (status) | portão no TSV | arquivo | só axiomas padrão | grau mín. | falta (5−grau) | nível | obstrução | verde |",
          "|---|---|---|---|---|---|---|---|---|---|---|"]
    for l in linhas:
        md.append("| {id} | {faithful} | {lig} | {t} | {a} | {x} | {g} | {d} | {n} | {o} | {v} |".format(n=l["nivel"], o=l["obstrucao"],
            id=l["id"], faithful=l["faithful"],
            lig=f'{l["ligacao"]} ({l["ligacao_status"]})' if l["ligacao"] else "—",
            t=l["portao_no_tsv"], a=l["portao_arquivo_existe"], x=l["portao_axiomas_padrao"],
            g=l["grau_minimo"], d=l["distancia_grau"], v=l["verde"]))
    md += ["", "## Vetor de exigências de Proved (0 não · 1 desconhecido · 2 sim; falta máxima = 28)", ""]
    nomes = list(linhas[0]["vetor_proved"])
    md.append("| Linha | " + " | ".join(nomes) + " | falta |")
    md.append("|---|" + "---|" * (len(nomes) + 1))
    for l in linhas:
        md.append("| " + l["id"] + " | " + " | ".join(str(l["vetor_proved"][n]) for n in nomes) + f' | {l["distancia_proved"]} |')
    md += ["", "`desconhecido` = exige revisão matemática que o gerador não faz (quantificadores, domínio, circularidade).",
           "", f"FINAL_ROOT verde: **{final}**"]
    open(os.path.join(RAIZ, "mcnf/registro_calculado.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")
    print("\n".join(md))

if __name__ == "__main__":
    sys.exit(main())
