#!/usr/bin/env python3
"""Contração de D_N por escala, medida na tabela de pesquisa/rodada2/dados/RH_Gram_DN.tsv (N ≤ 7999, dd).

Observação numérica, não prova (ATK.ContracaoDN.amostra_finita_nao_decide).
  Q2(N) = D_{2N}/D_N   duplicação: com D_N ~ C0/log N, Q2 → 1 (ATK.ContracaoDN.contracao_impossivel)
  S(N)  = D_{N²}/D_N   quadrado: com D_N ~ C0/log N, S → 1/2 (ATK.ContracaoMultiescala)
  ganhos relativos η_N = (D_N − D_{N+1})/D_N próximos de zero: passos sem redução
uso (da raiz do repositório): python3 -I atk-kernel/numerics/dn_escalas.py > atk-kernel/numerics/dn_escalas.json
"""
import json
import math
import sys

TSV = "pesquisa/rodada2/dados/RH_Gram_DN.tsv"
GAMMA = 0.5772156649015329


def main():
    D = {}
    for linha in open(TSV, encoding="utf-8"):
        if linha.startswith("N"):
            continue
        n, d, *_ = linha.split("\t")
        D[int(n)] = float(d)
    nmax = max(D)
    c0 = 2 + GAMMA - math.log(4 * math.pi)
    dup = []
    for a, b in [(10, 100), (100, 500), (500, 1000), (1000, 2000), (2000, nmax // 2)]:
        q = [D[2 * n] / D[n] for n in range(a, b + 1)]
        p = [math.log(n) / math.log(2 * n) for n in range(a, b + 1)]
        dup.append({"N": [a, b], "Q2_min": round(min(q), 4), "Q2_max": round(max(q), 4),
                    "Q2_media": round(sum(q) / len(q), 4), "previsao_media": round(sum(p) / len(p), 4)})
    quad = [{"N": n, "S": round(D[n * n] / D[n], 4)} for n in range(2, int(math.isqrt(nmax)) + 1)]
    s10 = [x["S"] for x in quad if x["N"] >= 10]
    eta = [(D[n] - D[n + 1]) / D[n] for n in range(100, nmax)]
    out = {
        "schema": "mcore.dn-escalas.v1",
        "status": "OBSERVED, not a kernel proof",
        "fonte": TSV,
        "N_max": nmax,
        "C0": round(c0, 7),
        "duplicacao": dup,
        "quadrado": quad,
        "quadrado_N_10_a_max": {"S_min": min(s10), "S_max": max(s10)},
        "passos_sem_reducao": {"faixa": [100, nmax - 1], "eta_menor_que_1e-6": sum(1 for e in eta if e < 1e-6),
                               "total": len(eta), "eta_negativo": sum(1 for e in eta if e < 0)},
        "leitura": ("Q2 sobe para 1 (sem q < 1 fixo, como o kernel prova sob o piso de BBLS/Burnol); "
                    "S fica perto de 1/2, a janela 1/2 ≤ q < 1 de ATK.ContracaoMultiescala."),
    }
    json.dump(out, sys.stdout, ensure_ascii=False, indent=1)
    print()


if __name__ == "__main__":
    main()
