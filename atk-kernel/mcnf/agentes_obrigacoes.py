#!/usr/bin/env python3
"""Um agente por item aberto (produtor, ponte, ligação) e o EXPOSITOR (prova, refutação, trivalência).

Uso (de dentro de atk-kernel/):
  python3 mcnf/agentes_obrigacoes.py            # relatório completo em Markdown
  python3 mcnf/agentes_obrigacoes.py O3         # um agente
  python3 mcnf/agentes_obrigacoes.py expor      # só o EXPOSITOR

O texto de "provar/refutar" é orientação matemática escrita, não resultado do kernel.
O valor (V, F, I) é calculado do auditor: V = o kernel aceitou a prova, F = aceitou a refutação,
I = indeterminado. I NÃO significa que o enunciado seja "meio verdadeiro" nem independente.
"""
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import universal_green as ug  # noqa: E402

# id: linha, relação com o alvo, provar (passos), refutar (testemunha), efeito da refutação, onde para
A = {
 "O1m": ("RH", "equivalente a RH (ATK.NecessidadeRH.rh_iff_DN)",
   ["para cada ε > 0, dar N e coeficientes c com resíduo de Báez-Duarte < ε, sem supor RH",
    "rota disponível: compilar a prova externa de RH (PR #203) e aplicar rh_iff_DN"],
   "uma constante δ > 0 com D_N ≥ δ para todo N (equivale a um zero com Re s ≠ 1/2)",
   "refuta RH",
   "não se conhece método direto; os coeficientes de Möbius suavizados só convergem sob RH"),
 "O2": ("Beal", "equivalente a Beal dados B2 e B8 (ATK.BealCompleto.beal_teorema_completo)",
   ["excluir a^x + b^y = c^z com a, b coprimos para todo (x,y,z) em ResidualFinal",
    "por assinatura: curva de Frey, modularidade, rebaixamento de nível, eliminar as formas novas",
    "o método precisa ser uniforme nos expoentes; família por família não esgota o domínio"],
   "naturais a, b, c > 0 e (x,y,z) em ResidualFinal, a e b coprimos, com a^x + b^y = c^z",
   "refuta Beal (é um contraexemplo direto)",
   "não há método uniforme conhecido; abc daria, no máximo, finitude"),
 "O3": ("NS", "suficiente para o alvo, junto com B3",
   ["para solução suave em [0,T), cotar a enstrofia por um B finito",
    "usar estrutura de Navier–Stokes (esticamento de vórtices, geometria da não linearidade)",
    "só energia e y' ≤ −a·y + b·y³ não bastam: ATK tem a comparação que explode (NSExplosao)"],
   "dado inicial admissível cuja solução suave tem enstrofia ilimitada em [0,T)",
   "matematicamente daria explosão e negaria (A), via unicidade; essa recíproca não está formalizada",
   "problema em aberto; o modelo médio de Tao explode, então o argumento não pode ser genérico"),
 "O4": ("PNP", "equivalente a P ≠ NP dada a ponte B4 (já no kernel)",
   ["mostrar que nenhuma máquina de tempo polinomial decide SAT",
    "caminho mais forte: cota superpolinomial de circuitos para uma família em NP"],
   "um algoritmo de tempo polinomial para SAT, com prova de correção e de tempo",
   "refuta: P = NP",
   "barreiras: relativização, provas naturais, algebrização; cotas explícitas conhecidas são lineares"),
 "O5": ("Hodge", "junto com B5 cobre todas as codimensões",
   ["para 2 ≤ p ≤ dim X − 2, escrever cada classe de Hodge racional como combinação de ciclos algébricos",
    "exige construir ciclos a partir de dados de Hodge"],
   "variedade projetiva suave e classe de Hodge racional no meio que não é algébrica",
   "refuta Hodge",
   "só casos particulares; com coeficientes inteiros o enunciado é falso (Atiyah–Hirzebruch)"),
 "O6": ("BSD", "com B6 dá a igualdade de posto para todo posto analítico",
   ["para posto analítico ≥ 2, construir os pontos independentes e limitar o posto por cima"],
   "curva E/Q com posto analítico ≥ 2 e posto algébrico diferente",
   "refuta BSD (parte do posto)",
   "pontos de Heegner são de torção nesse regime; falta construção substituta"),
 "O7": ("BSD", "segunda metade de BSD_FULL",
   ["provar Ш(E) finito para toda E/Q",
    "provar a fórmula do coeficiente líder: Ω·Reg·∏c_p·#Ш/#tors²"],
   "curva com Ш infinito ou coeficiente líder diferente da fórmula",
   "refuta BSD refinada",
   "finitude de Ш não é conhecida para nenhuma curva de posto ≥ 2"),
 "O8": ("YM", "suficiente para o alvo, junto com B7",
   ["para todo grupo compacto simples G, construir a medida contínua em R⁴ com os axiomas OS",
    "provar decaimento exponencial com taxa m > 0 sobrevivendo ao limite contínuo"],
   "prova de que, para algum G, não existe medida com esses axiomas e decaimento",
   "barra a rota; negar o enunciado oficial exige excluir toda construção, não só esta",
   "o limite contínuo 4D não abeliano não está construído"),
 "B2": ("Beal", "ponte: teorema publicado (Wiles; Taylor–Wiles)",
   ["compilar a redução ao repositório externo de Fermat (atk-fermat, ~530 h de CPU estimadas)",
    "ou formalizar o segundo caso para os primos restantes"],
   None, None, "falta compilação ou formalização, não matemática"),
 "B8": ("Beal", "ponte: Darmon–Merel 1997",
   ["formalizar x^p + y^p = z² e = z³ para primos p ≥ 5 via curvas de Frey e modularidade",
    "casos compostos já reduzidos no kernel (darmonMerel_iff_reduzido)"],
   None, None, "depende de modularidade, ausente da Mathlib"),
 "B5": ("Hodge", "ponte: Lefschetz (1,1) e Lefschetz difícil",
   ["formalizar a cohomologia de variedades e a sequência exponencial",
    "p = 1 por divisores; p = dim − 1 por Lefschetz difícil"],
   None, None, "depende de L3"),
 "B6": ("BSD", "ponte: Gross–Zagier, Kolyvagin, modularidade",
   ["formalizar modularidade de E/Q", "formalizar pontos de Heegner e a fórmula de Gross–Zagier",
    "formalizar os sistemas de Euler de Kolyvagin"],
   None, None, "projeto grande de formalização"),
 "B7": ("YM", "ponte: reconstrução de Osterwalder–Schrader",
   ["estender a reconstrução no tempo já no kernel (OSProcesso …) para medidas em R⁴",
    "obter covariância de Poincaré e a condição espectral"],
   None, None, "depende de L5"),
 "L3": ("Hodge", "ligação: modelo genuíno",
   ["construir cohomologia racional, decomposição de Hodge e classes de ciclos de variedades projetivas"],
   None, None, "não existe na Mathlib"),
 "L4": ("BSD", "ligação: modelo genuíno",
   ["completar o modelo: continuação analítica de L(E,s) e os invariantes da fórmula refinada"],
   None, None, "só a parte do posto está no kernel"),
 "L5": ("YM", "ligação: modelo genuíno",
   ["construir teoria de calibre 4D e o espectro do hamiltoniano sobre a estrutura Wightman de L5Base"],
   None, None, "não existe na Mathlib"),
}

ORDEM = {"F": 0, "I": 1, "V": 2}


def conj(valores):
    """Conjunção forte de Kleene."""
    return min(valores, key=ORDEM.__getitem__)


def neg(v):
    return {"V": "F", "F": "V", "I": "I"}[v]


def dados():
    gates = json.load(open(os.path.join(ROOT, "scripts", "terminal_gates.json"), encoding="utf-8"))
    obl = {o["id"]: o for o in json.load(open(os.path.join(ROOT, "scripts", "obligations.json"),
                                               encoding="utf-8"))["obligations"]}
    return gates, obl, ug.compute(ROOT)


def agente(i, obl):
    linha, rel, provar, refutar, efeito, para = A[i]
    o = obl.get(i, {})
    lean = o.get("lean")
    if i == "O2":  # o registro guarda a forma antiga; o portão exige o residual final
        lean = f"ATK.BealCompleto.ExclusaoResidualFinal (registro antigo: {lean})"
    return {"agente": i, "linha": linha, "tipo": o.get("kind"), "lean": lean, "status": o.get("status"),
            "valor": "V" if o.get("status") in ("CLOSED", "PROVADA_NO_KERNEL") else "I", "relacao": rel,
            "como_provar": provar,
            "como_refutar": refutar or "não se aplica (teorema publicado ou construção)",
            "efeito_da_refutacao": efeito, "onde_para": para}


def expositor(gates, obl, res):
    cfg = {l["id"]: l for l in gates["lines"]}
    linhas = []
    for l in res["lines"]:
        if l["estado"] == "INCONSISTENTE":
            raise SystemExit(f"{l['id']}: prova e refutação certificadas ao mesmo tempo")
        v = {"PROVADA": "V", "REFUTADA": "F"}.get(l["estado"], "I")
        c = cfg[l["id"]]
        linhas.append({"linha": l["id"], "valor": v, "valor_da_negacao": neg(v),
                       "prova": f"theorem {c['gate_theorem']} : {c['statement']}",
                       "refutacao": f"theorem {c['refutation_gate_theorem']} : {c['refutation_statement']}",
                       "refutacao_significa": c.get("refutation_meaning"),
                       "abertos": [i for i, a in A.items() if a[0] == l["id"]]})
    return {"linhas": linhas, "conjuncao_das_sete": conj([x["valor"] for x in linhas]),
            "FINAL_ROOT": res["summary"]["FINAL_ROOT"]}


def markdown(gates, obl, res):
    e = expositor(gates, obl, res)
    m = ["# Agentes das obrigações e EXPOSITOR", "",
         "Valores: **V** prova aceita pelo kernel · **F** refutação aceita · **I** indeterminado.",
         "O texto de provar e refutar é orientação escrita; os valores vêm do auditor.", "",
         "## Lógica trivalente (Kleene forte)", "",
         "| p | ¬p | p∧V | p∧I | p∧F |", "|---|---|---|---|---|"]
    m += [f"| {p} | {neg(p)} | {conj([p, 'V'])} | {conj([p, 'I'])} | {conj([p, 'F'])} |" for p in "VIF"]
    m += ["", "## EXPOSITOR", "", "| Linha | Valor | Portão de prova | Portão de refutação |", "|---|---|---|---|"]
    m += [f"| {x['linha']} | {x['valor']} | `{x['prova']}` | `{x['refutacao']}` |" for x in e["linhas"]]
    m += ["", f"Conjunção das sete: **{e['conjuncao_das_sete']}** · `FINAL_ROOT = {e['FINAL_ROOT'] or 'null'}`. "
          "Uma linha refutada conta como resolvida, não como verde."]
    for x in e["linhas"]:
        m += ["", f"## {x['linha']}", "", f"Refutar a linha: {x['refutacao_significa']}."]
        for i in x["abertos"]:
            a = agente(i, obl)
            m += ["", f"### Agente {i} · valor {a['valor']} · {a['status']}", "",
                  f"- **Enunciado Lean:** `{a['lean']}`", f"- **Relação:** {a['relacao']}", "- **Provar:**"]
            m += [f"  {n}. {p}" for n, p in enumerate(a["como_provar"], 1)]
            m.append(f"- **Refutar:** {a['como_refutar']}" +
                     (f" → {a['efeito_da_refutacao']}" if a["efeito_da_refutacao"] else ""))
            m.append(f"- **Onde para hoje:** {a['onde_para']}")
    return "\n".join(m) + "\n"


def main(argv):
    d = dados()
    if not argv:
        print(markdown(*d), end="")
    elif argv[0] == "expor":
        print(json.dumps(expositor(*d), ensure_ascii=False, indent=1))
    elif argv[0] in A:
        print(json.dumps(agente(argv[0], d[1]), ensure_ascii=False, indent=1))
    else:
        print(__doc__)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
