#!/usr/bin/env python3
"""Oráculo de rotas: para cada dependência pendente do FINAL_ROOT, a sequência exata de enunciados Lean
até o kernel aceitar a obrigação, marcando o que já compila, o que falta e o que equivale ao problema.

uso (da raiz do repositório): python3 -I atk-kernel/mcnf/oraculo_rotas.py

Cada rota é uma lista ordenada de passos (teorema do núcleo, arquivo:linha, enunciado, estado no kernel)
que termina num ELO: o único enunciado que falta. A classe do elo diz o que ele é:
  EQUIVALENTE_AO_PROBLEMA  → provar o elo é provar o próprio problema em aberto;
  RESULTADO_PUBLICADO      → teorema da literatura ainda não formalizado no núcleo (prova interna a escrever);
  PARAMETRO                → falta escolher/construir um objeto (modelo genuíno, constante K);
  ABERTO                   → enunciado aberto que não é o problema inteiro.
A composição de cada rota está em atk-kernel/ATK/RotasOraculo.lean (rota_X : elo → obrigação), sem sorry e
sem axioma; enquanto o gate não a compilar, o estado é AGUARDA_KERNEL; com o módulo COMPILADO em KERNEL_DELTA, ACEITA_PELO_KERNEL (a composição, não a obrigação). Nenhum estado do registro muda aqui.
Saídas: registro/ROTAS_ORACULO.json e .md, sem nulos.
"""
import importlib.util
import json
import os
import re

RAIZ = os.getcwd()
_s = importlib.util.spec_from_file_location("dp", os.path.join(RAIZ, "atk-kernel/mcnf/dependencias_preenchidas.py"))
dp = importlib.util.module_from_spec(_s)
_s.loader.exec_module(dp)

# Rotas escolhidas pelo oráculo: passos (nome curto do teorema, papel) e o elo que falta.
ROTAS = {
    "O1": ([("ATK.QuantitativeClosure.inhabited_iff", "equivalência")],
           "Nonempty ATK.QuantitativeClosure.Parameter", "PARAMETRO",
           "achar K com energy N ≤ K para todo N; equivale a O1"),
    "O1m": ([("ATK.QuantitativeClosure.inhabited_iff", "equivalência"),
             ("ATK.Conditional.Riemann.DN_tendsto_zero", "produtor")],
            "Nonempty ATK.QuantitativeClosure.Parameter", "PARAMETRO",
            "o mesmo K de O1 (O1 implica O1m; O1m sozinho equivale a RH por rh_iff_DN)"),
    "O2": ([("ATK.UnifiedObligations.O2_lado_prova", "produtor")],
           "∀ B, ATK.UnifiedObligations.bealCaixa B", "EQUIVALENTE_AO_PROBLEMA",
           "cada caixa B é decidível no kernel (LogicaClassica.caixaDec_iff); todas juntas são a conjectura de Beal"),
    "O3": ([("ATK.PonteNS.cota_de_clayA", "produtor")],
           "ATK.PonteNS.EnstrofiaGlobal ∧ ClayStatementA modeloNS", "EQUIVALENTE_AO_PROBLEMA",
           "a cota a priori sai do enunciado A de Clay para NS"),
    "O4": ([("ATK.ProducerExactness.pnp_separate_exact", "equivalência")],
           "ATK.Conditional.PvsNP.PneNP ATK.ModeloPNP.modeloPNP", "EQUIVALENTE_AO_PROBLEMA",
           "PneNP do modelo genuíno é P ≠ NP"),
    "O6": ([("ATK.SD001BSDResidualThreshold.genuine_R05_directions", "equivalência")],
           "UpperRank modeloCompleto ∧ LowerRank modeloCompleto", "ABERTO",
           "as duas desigualdades de posto para posto analítico ≥ 2"),
    "O7": ([("ATK.BSDRefinada.refinedOpen_iff", "equivalência")],
           "∀ E : WeierstrassCurve ℚ, E.IsElliptic → ATK.BSDRefinada.FormulaRefinada E", "ABERTO",
           "a fórmula refinada de BSD para toda curva elíptica sobre ℚ"),
    "Mod": ([("ATK.BSDRefinada.refinedOpen_iff", "equivalência"),
             ("ATK.BSDContinuationBound.modularidade_of_refined", "produtor")],
            "∀ E : WeierstrassCurve ℚ, E.IsElliptic → ATK.BSDRefinada.FormulaRefinada E", "ABERTO",
            "o elo de O7; por outro caminho, o teorema de modularidade publicado (modularidade_iff_continuation)"),
    "B6": ([("ATK.UMRFBSDAttack.classical_rank_iff_directions", "equivalência")],
           "ATK.LigacaoBSD.ClayBSD", "EQUIVALENTE_AO_PROBLEMA",
           "por esta rota o elo é o enunciado de posto de Clay; por outra, o teorema publicado de Gross–Zagier–Kolyvagin a formalizar"),
    "B8": ([("ATK.DarmonMerelSeis.darmonMerel_iff_reduzido", "equivalência")],
           "(DMSq 9 ∧ ∀ p primo ≥ 5, DMSq p) ∧ (DMCube 4 ∧ ∀ p primo ≥ 5, DMCube p)", "RESULTADO_PUBLICADO",
           "as famílias de Darmon–Merel (resultado publicado) a formalizar"),
    "B2": ([("ATK.FermatRegular.flt_iff_irregulares", "equivalência")],
           "∀ p primo ≥ 23 irregular, FermatLastTheoremFor p", "RESULTADO_PUBLICADO",
           "Wiles; no registro é VERIFIED_EXTERNAL e fica fora da prova interna"),
}
SEM_REDUCAO = {
    "B5": ("RESULTADO_PUBLICADO", "casos conhecidos de Hodge (Lefschetz (1,1) e dimensão complementar) a formalizar"),
    "B7": ("RESULTADO_PUBLICADO", "reconstrução de Osterwalder–Schrader a formalizar, sobre o modelo de L5"),
    "B10": ("RESULTADO_PUBLICADO", "N(T)/T → ∞ (Riemann–von Mangoldt) a formalizar"),
    "O5": ("EQUIVALENTE_AO_PROBLEMA", "codimensão do meio de Hodge: é o núcleo aberto da conjectura"),
    "O8": ("EQUIVALENTE_AO_PROBLEMA", "Yang–Mills 4D construtivo; depende antes do modelo genuíno de L5"),
    "L3": ("PARAMETRO", "um HodgeModel genuíno (só há modelos vácuos em ModelFidelity)"),
    "L5": ("PARAMETRO", "um YMModel genuíno (só há modelos vácuos em ModelFidelity e F1YM)"),
    "L4": ("ABERTO", "fidelidade da parte do posto de modeloPosto; o motor não processou (tipo da obrigação não casa)"),
}
LEAN = "atk-kernel/ATK/RotasOraculo.lean"


def main():
    decls = dp.declaracoes()
    por_nome = {}
    for d in decls:
        mod = d["modulo"]
        ns = mod  # nome completo provável: namespace do arquivo + teorema
        por_nome.setdefault(d["teorema"], []).append(d)
    src_rotas = open(os.path.join(RAIZ, LEAN), encoding="utf-8").read() if os.path.exists(os.path.join(RAIZ, LEAN)) else ""
    deps = {o["id"]: o for o in json.load(open(os.path.join(RAIZ, "registro/DEPENDENCIAS_PREENCHIDAS.json"),
                                               encoding="utf-8"))["obrigacoes"]}
    out = []
    for oid, o in deps.items():
        linha = {"id": oid, "estado_registro": o["estado"], "alvo_lean": o["tipo_lean"]}
        if oid in ROTAS:
            passos_spec, elo, classe, nota = ROTAS[oid]
            passos = []
            for nome, papel in passos_spec:
                curto = nome.split(".")[-1]
                cands = [d for d in por_nome.get(curto, []) if nome.startswith(d["modulo"].rsplit(".", 0)[0].split(".")[0])]
                alvo = [d for d in cands if nome.endswith(d["teorema"]) and nome.split(".")[1] in d["modulo"]] or cands
                d = alvo[0] if alvo else None
                passos.append({
                    "teorema": nome, "papel": papel,
                    "arquivo": f"{d['arquivo']}:{d['linha']}" if d else "não encontrado na HEAD",
                    "enunciado": (" ".join((d["hipoteses"] + " : " + d["conclusao"]).split()) if d else "não encontrado"),
                    "kernel": dp.kernel(d["modulo"]) if d else "SEM_REGISTRO_KERNEL",
                })
            tem_lean = f"theorem rota_{oid}" in src_rotas or f"theorem rota_{oid} " in src_rotas
            k_rotas = dp.kernel("ATK.RotasOraculo") if tem_lean else "SEM_REGISTRO_KERNEL"
            linha.update({
                "passos": passos, "elo_que_falta": elo, "classe_do_elo": classe, "nota": nota,
                "composicao_lean": (f"{LEAN}: ATK.RotasOraculo.rota_{oid}" if tem_lean else "só no registro (elo externo ao núcleo)"),
                "estado_composicao": ("ACEITA_PELO_KERNEL" if tem_lean and k_rotas == "COMPILADO"
                                      else "AGUARDA_KERNEL" if tem_lean else "SEM_COMPOSICAO"),
                "kernel_composicao": k_rotas,
            })
        else:
            classe, nota = SEM_REDUCAO.get(oid, ("ABERTO", "sem redução no núcleo"))
            folha = o.get("motor_goals", {}).get("folha_minima_lean", ["sem folha registrada"])
            linha.update({
                "passos": [], "elo_que_falta": " ; ".join(" ".join(f.split()) for f in folha),
                "classe_do_elo": classe, "nota": nota,
                "composicao_lean": "nenhuma: o elo é o próprio enunciado mínimo (pesquisa/motor_goals/resultados/final.json)",
                "estado_composicao": "SEM_COMPOSICAO",
            })
        linha["muda_estado"] = False
        out.append(linha)
    resumo = {}
    for l in out:
        resumo[l["classe_do_elo"]] = resumo.get(l["classe_do_elo"], 0) + 1
    doc = {"schema": "mcore.registro.v1/rotas-oraculo",
           "regra": "rota = passos aceitos pelo kernel + um elo que falta; a obrigação só muda de estado quando o elo tiver prova interna aceita pelo kernel",
           "lean": LEAN, "resumo": {"dependencias": len(out), "por_classe_do_elo": resumo,
                                     "com_composicao_lean": sum(l["estado_composicao"] in ("AGUARDA_KERNEL", "ACEITA_PELO_KERNEL") for l in out),
                                     "composicao_aceita_pelo_kernel": sum(l["estado_composicao"] == "ACEITA_PELO_KERNEL" for l in out)},
           "rotas": out}
    json.dump(doc, open(os.path.join(RAIZ, "registro/ROTAS_ORACULO.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    md = ["# Rotas do oráculo até o kernel", "",
          "Gerado por `atk-kernel/mcnf/oraculo_rotas.py`. Cada rota compõe peças já aceitas pelo kernel e termina no único elo que falta. "
          f"A composição está em `{LEAN}` (`rota_X : elo → obrigação`, sem sorry nem axioma); kernel: "
          f"{dp.kernel('ATK.RotasOraculo')}. Composição aceita não fecha a obrigação: o elo continua aberto. Nenhum estado mudou.", "",
          "| Id | Estado | Sequência (teoremas do núcleo) | Elo que falta | Classe do elo |", "|---|---|---|---|---|"]
    for l in out:
        seq = " → ".join(f"`{p['teorema'].split('.')[-1]}` ({p['kernel']})" for p in l["passos"]) or "—"
        md.append(f"| {l['id']} | {l['estado_registro']} | {seq} | `{l['elo_que_falta'][:120]}` | {l['classe_do_elo']}: {l['nota']} |")
    open(os.path.join(RAIZ, "registro/ROTAS_ORACULO.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")
    print(json.dumps(doc["resumo"], ensure_ascii=False))


if __name__ == "__main__":
    main()
