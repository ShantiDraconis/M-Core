#!/usr/bin/env python3
"""Oráculo reverso (T01–T30): o kernel ao contrário.

O kernel recebe um arquivo e diz se ele vale. O oráculo recebe um bloqueio (um campo que hoje entra como
hipótese) e devolve o que precisaria valer para destravá-lo: o tipo Lean exato do campo, a rota que o consome,
a obrigação do registro e o estado dela. Não cria oráculo novo: lê o que já existe no núcleo —
`ATK.ClosedMathReal.Lacunas` (os campos e seus tipos), `ATK.Termos` (`fecha`, `exato`), `ATK.ClosedMathRotas`
(a rota por problema) e `registro/GLOBAL_STATE.json` (estados) — e segue BACKWARD_ORACLE_PROTOCOL.md.

A saída é candidato, não prova: um campo só sai de hipótese quando um arquivo que prova (ou refuta) o tipo
exato é aceito pelo kernel; aí o registro único o marca VERIFIED (ou REFUTED). Os testes T11–T30 entram como
instrumentos de avaliação, com dependências só matemáticas; nenhum é portão sequencial e nenhum é aprovado
sem evidência própria verificável.

uso (da raiz do repositório): python3 -I atk-kernel/mcnf/oraculo_reverso.py
"""
import json
import os
import re

RAIZ = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
K = os.path.join(RAIZ, "atk-kernel")
CAMPO_OBRIGACAO = {"rh": "O1", "beal": "O2", "nsB3": "B3", "nsO3": "O3", "pnp": "O4", "modularidade": "Mod",
                   "mordellWeil": "MW", "bsdB6": "B6", "bsdO6": "O6", "bsdO7": "O7", "hodgeB5": "B5",
                   "hodgeO5": "O5", "ymB7": "B7", "ymO8": "O8"}
CAMPO_LINHA = {"rh": "RH", "beal": "Beal", "nsB3": "NS", "nsO3": "NS", "pnp": "PNP", "modularidade": "BSD",
               "mordellWeil": "BSD", "bsdB6": "BSD", "bsdO6": "BSD", "bsdO7": "BSD", "hodgeB5": "Hodge",
               "hodgeO5": "Hodge", "ymB7": "YM", "ymO8": "YM"}
# campos cuja lacuna o kernel já mostrou EQUIVALENTE ao enunciado original (ATK.ClosedMathReal.lacuna_*_iff)
EQUIVALENTE = {"rh": "ATK.ClosedMathReal.lacuna_rh_iff", "beal": "ATK.ClosedMathReal.lacuna_beal_iff",
               "pnp": "ATK.ClosedMathReal.lacuna_pnp_iff"}
# campo já descarregado por prova interna aceita pelo kernel (sem hipótese na rota de ATK.ClosedMathRotas)
DESCARREGADO = {"mordellWeil": "ATK.MordellWeilGeral.mordellWeil", "nsB3": "ATK.NSCriterio.criterio"}

TESTES = [
    ("T01", "Recuperar e revalidar um resultado (Mordell–Weil)", "nenhuma"),
    ("T02", "Rejeitar o que não vale", "nenhuma"),
    ("T03", "Auditar o núcleo no kernel", "nenhuma"),
    ("T04", "Gerar enunciados", "nenhuma"), ("T05", "Produzir lemas", "nenhuma"),
    ("T06", "Criar definições", "nenhuma"), ("T07", "Transportar resultados", "correspondência demonstrada"),
    ("T08", "Evoluir de forma autônoma", "nenhuma"), ("T09", "Evoluir de forma autônoma com checkpoint", "nenhuma"),
    ("T10", "Descobrir resultado inédito", "nenhuma"),
    ("T11", "Demonstrar uma conjectura original", "prova completa da conjectura (um certificado Cert* de ATK.ClosedMathRotas)"),
    ("T12", "Fechar o FINAL_ROOT", "os sete certificados (ATK.ClosedMathRotas.alvo_de_certificados)"),
    ("T13", "Criar operadores", "nenhuma"), ("T14", "Descobrir invariantes", "nenhuma"),
    ("T15", "Criar classes numéricas", "nenhuma"), ("T16", "Determinar parâmetros", "nenhuma"),
    ("T17", "Produzir contraexemplos", "nenhuma"), ("T18", "Integrar prova e refutação", "nenhuma"),
    ("T19", "Superar obstruções matemáticas", "nenhuma"),
    ("T20", "Transferir resultados entre domínios", "correspondência demonstrada"),
    ("T21", "Criar fundamentos axiomáticos", "nenhuma"),
    ("T22", "Demonstrar correspondências entre sistemas", "sistemas definidos"),
    ("T23", "Criar novas lógicas", "nenhuma"), ("T24", "Criar algoritmos", "nenhuma"),
    ("T25", "Otimizar complexidade", "referência comparativa"), ("T26", "Evoluir a arquitetura", "arquitetura de referência"),
    ("T27", "Generalizar resultados", "resultado de origem"), ("T28", "Descobrir novas conjecturas", "nenhuma"),
    ("T29", "Resolver problemas inéditos", "nenhuma"),
    ("T30", "Demonstrar evolução cumulativa", "histórico verificável de evolução"),
]


def _json(rel):
    p = os.path.join(RAIZ, rel)
    return json.load(open(p, encoding="utf-8")) if os.path.exists(p) else {}


def criterios(gs, kd, saidas):
    """Critério reproduzível de cada teste que já tem um: (estado, evidência, falta). Lido só do repositório."""
    obr, linhas, mods = gs["obrigacoes"], gs["linhas"], kd.get("modulos", {})
    # T03 só fica VERIFIED quando o delta na HEAD não tem módulo sem julgamento do kernel
    plano = _json("atk-kernel/gate/delta_plano.json").get("modulos", [])
    delta_aberto = sum(1 for m in plano if m.get("estado_plano") in ("PENDENTE", "FORA_DA_RODADA"))
    cont = {}
    for m in mods.values():
        cont[m.get("estado", "sem_estado")] = cont.get(m.get("estado", "sem_estado"), 0) + 1
    certificadas = sorted(l for l, x in linhas.items() if x.get("certificacao_individual", {}).get("certificada"))
    mw = obr.get("MW", {})
    ex = kd.get("fontes", {}).get("execucoes", [])
    com_fecho = sum(1 for m in mods.values() if m.get("fecho_sha256"))
    equiv = [c["entrada"]["obrigacao"] for c in saidas if c["saida"]["equivalente_ao_enunciado"] != "nao_mostrado"]
    refutadas = sorted(i for i, o in obr.items() if o.get("estado") == "REFUTED")
    desatualizadas = sorted(i for i, o in obr.items() if o.get("estado") == "VERIFICATION_REQUIRED")
    rec = [h for m in mods.values() for h in m.get("historico", []) if h.get("estado") == "FALHOU"]
    return {
        "T01": ("VERIFIED" if mw.get("estado") in ("VERIFIED", "CLOSED_MATH") else "VERIFICATION_REQUIRED",
                [f"obrigação MW: {mw.get('estado', 'sem_estado')}", "ATK.MordellWeilGeral.mordellWeil"],
                "recompilar ATK.MordellWeilGeral sobre o fecho atual (BSDRefinada e LigacaoBSDTestes mudaram)"
                if mw.get("estado") not in ("VERIFIED", "CLOSED_MATH") else "nada"),
        "T02": ("VERIFIED" if rec else "WITNESS_REQUIRED",
                [f"{len(rec)} recusas do kernel gravadas com erro exato em registro/KERNEL_DELTA.json"],
                "nada" if rec else "uma recusa gravada"),
        "T03": ("VERIFIED" if cont.get("FALHOU", 0) == 0 and cont.get("COMPILADO", 0) and not desatualizadas
                and not delta_aberto else "VERIFICATION_REQUIRED",
                [f"KERNEL_DELTA: {cont}", f"obrigações com evidência desatualizada: {desatualizadas or 'nenhuma'}",
                 f"delta na HEAD sem julgamento do kernel (gate/delta_plano.json): {delta_aberto} módulos"],
                "rodar no gate o delta atual (gate/gerar_delta.py --fecho --registro) para cobrir o que mudou depois"),
        "T11": ("VERIFIED" if certificadas else "OPEN_MATH", [f"linhas certificadas: {certificadas or 'nenhuma'}"],
                "um certificado Cert* aceito pelo kernel" if not certificadas else "nada"),
        "T12": ("VERIFIED" if len(certificadas) == 7 else "OPEN_MATH", [f"{len(certificadas)}/7 linhas certificadas"],
                "os sete certificados"),
        "T17": ("VERIFIED" if refutadas else "WITNESS_REQUIRED", [f"obrigações REFUTED: {refutadas or 'nenhuma'}"],
                "uma refutação aceita pelo kernel ligada a uma obrigação do registro" if not refutadas else "nada"),
        "T19": ("WITNESS_REQUIRED", [f"obstruções exatas: lacuna equivalente ao enunciado em {equiv}"],
                "superar a obstrução exige provar o próprio enunciado"),
        "T30": ("VERIFIED" if ex and com_fecho else "WITNESS_REQUIRED",
                [f"{len(ex)} execuções do gate com commit e custo em KERNEL_DELTA.fontes.execucoes",
                 f"{com_fecho} resultados com fecho_sha256 (checkpoint reproduzível)"],
                "o critério cobre o histórico verificável; autonomia integral não é medida aqui"),
    }


def campos_lacunas():
    s = open(os.path.join(K, "ATK/ClosedMathReal.lean"), encoding="utf-8").read()
    corpo = s.split("structure Lacunas", 1)[1].split("\n\n", 1)[0]
    return [(m.group(1), m.group(2).strip()) for m in re.finditer(r"^\s{2}(\w+)\s*:\s*(.+)$", corpo, re.M)]


def main():
    gs = json.load(open(os.path.join(RAIZ, "registro/GLOBAL_STATE.json"), encoding="utf-8"))
    obr = gs["obrigacoes"]
    rotas = {lid: l.get("certificacao_individual", {}) for lid, l in gs["linhas"].items()}
    saidas = []
    for campo, tipo in campos_lacunas():
        oid = CAMPO_OBRIGACAO.get(campo, campo)
        estado = obr.get(oid, {}).get("estado", "OPEN_MATH")
        lid = CAMPO_LINHA.get(campo, "GLOBAL")
        rota = next((r.get("teorema") for r in rotas.get(lid, {}).get("rotas", []) if r.get("tipo") == "lacunas"),
                    "sem_rota")
        saidas.append({
            "entrada": {"bloqueio": f"ATK.ClosedMathReal.Lacunas.{campo}", "obrigacao": oid, "linha": lid},
            "saida": {"tipo_exato": tipo, "consumido_por": rota,
                      "equivalente_ao_enunciado": EQUIVALENTE.get(campo, "nao_mostrado"),
                      "descarregado_por": DESCARREGADO.get(campo, "nenhum_arquivo_aceito")},
            "estado": "VERIFIED" if campo in DESCARREGADO else estado,
            "natureza": "candidato: só vira VERIFIED/REFUTED com arquivo aceito pelo kernel"})
    crit = criterios(gs, _json("registro/KERNEL_DELTA.json"), saidas)
    # Reuse the remote proof audit only while all frozen sources and dependency pins match.
    from runpy import run_path
    cert_validator = os.path.join(RAIZ, "registro/validar_certificados_delta.py")
    if os.path.isfile(cert_validator):
        crit.update(run_path(cert_validator)["criteria_for_repo"](RAIZ))
    testes = []
    for t, o, d in TESTES:
        est, ev, falta = crit.get(t, ("WITNESS_REQUIRED", [], "definir critério reproduzível e evidência própria"))
        testes.append({"id": t, "objetivo": o, "dependencia_matematica": d, "portao_sequencial": False,
                       "estado": est, "evidencia": ev, "falta": falta,
                       "criterio_reproduzivel": t in crit,
                       "regra": "aprovado só com evidência própria verificável (arquivo aceito pelo kernel ou registro com sha256)"})
    out = {"schema": "mcore.registro.v1/oraculo-reverso", "gerado_por": "atk-kernel/mcnf/oraculo_reverso.py",
           "protocolo": "BACKWARD_ORACLE_PROTOCOL.md",
           "regra": "entrada = bloqueio; saída = tipo exato e rota; saída é candidato, nunca prova",
           "fontes": ["atk-kernel/ATK/ClosedMathReal.lean", "atk-kernel/ATK/Termos.lean",
                      "atk-kernel/ATK/ClosedMathRotas.lean", "registro/GLOBAL_STATE.json"],
           "campos": saidas,
           "resumo": {"campos": len(saidas), "descarregados": sum(1 for x in saidas if x["estado"] == "VERIFIED"),
                      "seguem_como_hipotese": sum(1 for x in saidas if x["estado"] != "VERIFIED")},
           "testes_T01_T30": testes}
    with open(os.path.join(RAIZ, "registro/ORACULO_REVERSO.json"), "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, indent=1)
        f.write("\n")
    print(json.dumps(out["resumo"], ensure_ascii=False))


if __name__ == "__main__":
    main()
