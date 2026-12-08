#!/usr/bin/env python3
"""Mapa proposta -> obrigacao. A parte das linhas e calculada dos JSON; a tabela de propostas e
uma leitura escrita a mao, e cada teorema citado e procurado no TSV de axiomas registrado.
Nao roda Lean e nao certifica nada. Uso (de atk-kernel/): python3 -I mcnf/conexoes.py"""
import json, os
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
gates = json.load(open(os.path.join(R, "scripts/terminal_gates.json"), encoding="utf-8"))["lines"]
obl = {o["id"]: o for o in json.load(open(os.path.join(R, "scripts/obligations.json"), encoding="utf-8"))["obligations"]}
tsv = open(os.path.join(R, "audits/auditoria_axiomas.tsv"), encoding="utf-8").read().split()
nomes = set(tsv)

# (proposta, alvo, tipo de conexao, o que da para concluir, teoremas citados)
P = [
 ("Rota de aproximacao arbitraria (AdaptiveRoutes)", "O1m", "EQUIVALENTE", "mesma dificuldade de RH", ["ATK.NecessidadeRH.rh_iff_iInf_DN"]),
 ("A42: testemunhas, D_N < 8/25 para N>=6", "O1m", "JA SUPERADA", "o repositorio ja tem D_2 < 0,29 (CI de 25/11 passou; ausente do TSV) e D_N e decrescente", ["ATK.GramDois.D2_cotas", "ATK.RiemannConcrete.DN_antitone"]),
 ("A39: momento da cauda S_N = soma c_k/k", "O1m", "NECESSARIA", "residuo >= S_N^2; toda sequencia testemunha precisa de S_N -> 0", []),
 ("A40: contracao x_{n+1} = L + q(x_n - L)", "O1m", "ROTA FECHADA", "com o piso logaritmico (publicado, hipotese PisoLog) nao ha q<1 com D_2N <= q D_N", ["ATK.FinalRoot.rota_contracao_morta"]),
 ("Zeros direcionados (null^+): D_N -> 0 por cima", "O1m", "EQUIVALENTE", "como D_N >= 0, e o proprio O1m com outro nome", ["ATK.NecessidadeRH.rh_iff_DN"]),
 ("Grandezas: D_N como termo de ordem positiva em 1/log N", "O1m", "SUFICIENTE (mais forte)", "daria RH; a algebra nao fornece a estimativa", []),
 ("A38: Beal_final e B8 e B2 => Beal", "O2", "JA PROVADA", "e a reducao que o repositorio ja tem", ["ATK.BealCompleto.beal_teorema_completo"]),
 ("Exclusao modulo 4 (impar, impar, quadrado par)", "O2", "SUBCASO", "elementar; ainda nao ligada aos expoentes da rota residual", []),
 ("Duas cotas de enstrofia por meio intervalo", "O3", "EQUIVALENTE", "tome B = C", []),
 ("Linguagem separadora arbitraria", "O4", "EQUIVALENTE", "mesma dificuldade de SAT fora de P (com B4)", []),
 ("Familia geradora de classes algebricas", "O5", "EQUIVALENTE", "reescreve a inclusao H <= A", []),
 ("Duas desigualdades de posto", "O6", "EQUIVALENTE", "antissimetria", []),
 ("Monotonia da lacuna espectral", "O8", "FERRAMENTA", "enfraquece uma lacuna ja provada; nao produz nenhuma", []),
 ("Dependencia do modelo (Hodge, BSD, YM)", "L3 L4 L5", "NECESSARIA (nao compilada)", "sem o modelo genuino o enunciado parametrico nao decide nada", []),
 ("MCoreFalta: a falta como conjunto de obrigacoes", "todas", "CONTABILIDADE", "mede e propaga lacunas; nao preenche", []),
 ("Tipos de nulo, indeterminados, marcas em true/false", "nenhuma", "SEM CONEXAO ACHADA", "os sete enunciados usam igualdade usual; nenhuma lema liga as marcas a um produtor", []),
 ("Eixo Riemann, ATK-I, Terceiro Templo", "nenhuma", "NAO EXAMINADA", "ficaram fora desta rodada", []),
]

md = ["# Conexoes propostas x obrigacoes", "", "Gerado por `mcnf/conexoes.py`. Nao roda Lean; nao certifica nada.", "",
      "## Linhas (calculado dos JSON)", "", "| Linha | Pontes | Obrigacoes abertas | Ligacao |", "|---|---|---|---|"]
for l in gates:
    fmt = lambda ids: ", ".join(f"{i} {obl[i]['status']}" for i in ids if i in obl) or "—"
    lk = l.get("linking"); lk = [lk] if isinstance(lk, str) else []
    md.append(f"| {l['id']} | {fmt(l.get('bridges') or [])} | {fmt(l.get('obligations') or [])} | {fmt(lk)} |")
md += ["", "## Propostas (leitura; teoremas conferidos no TSV)", "", "| Proposta | Alvo | Conexao | Conclusao | Teoremas no TSV |", "|---|---|---|---|---|"]
faltam = []
for p, alvo, tipo, txt, ts in P:
    marcas = []
    for t in ts:
        ok = t in nomes
        if not ok: faltam.append(t)
        marcas.append(f"`{t}`" + ("" if ok else " (fora do TSV)"))
    md.append(f"| {p} | {alvo} | {tipo} | {txt} | {', '.join(marcas) or '—'} |")
open(os.path.join(R, "mcnf/CONEXOES.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")
print("propostas:", len(P), "| teoremas citados ausentes do TSV:", faltam or "nenhum")
