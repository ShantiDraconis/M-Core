#!/usr/bin/env python3
"""Registro unificado de agentes (até 100) com ids únicos por família. Registro ≠ execução.

Famílias: W01–W16 (trabalho, contratos de agentes_pesquisa.mjs), J01–J14 (juízes, idem),
A01–A42 (equipe21/42 em Python), A43–A100 (propostas; ids novos). Os ids A01–A16 da família W
na proposta externa colidem com A01–A16 de agentes21.py: aqui a família externa usa o prefixo W.
Cada entrada: id, nome, fase, status (`executavel` | `contrato` | `proposta` | `adiado_fora_de_escopo`).
Só A75 (índice de teoremas deste repo) ganha execução nova. Escreve mcnf/registro_agentes.json.
"""
import collections, json, os, re
AQUI = os.path.dirname(os.path.abspath(__file__)); RAIZ = os.path.dirname(AQUI)
W = ["Coordenador", "Formalizador de lacunas", "Propositor de fechamento", "Construtor de pontes", "Construtor de modelos", "Demonstrador",
     "Adversário", "Formalizador Lean", "Fechador de produtores", "Fechador de provas", "Revisor por pares A", "Revisor por pares B",
     "Jornal científico", "Reprodutor", "Auditor terminal", "Arquivista"]
JU = ["Enunciado fixado", "Hipóteses não descarregadas", "Quantificadores", "Domínio", "Dependências demonstradas", "Circularidade",
      "Declaração do teorema", "Compilação", "Axiomas permitidos", "Ausência de lacunas formais", "Identidade com o tipo oficial",
      "Ligação com o modelo genuíno", "Fidelidade semântica", "Atualidade e integridade da auditoria"]
NOVOS = {  # A43..A100 conforme a proposta de 100 (a numeração A43–A58 cobre as 7 linhas × 4 = 28 -> ver abaixo)
 "linhas": {"RH": ["Análise espectral", "Função zeta", "Aproximação de Báez-Duarte", "Estimativas assintóticas"],
            "Beal": ["Valorações", "Curvas de Frey", "Formas modulares", "Descida aritmética"],
            "NS": ["Vorticidade", "Regularidade", "Análise harmônica", "Absorção energética"],
            "PNP": ["Limites inferiores", "Máquinas de Turing", "Circuitos", "Barreiras de complexidade"],
            "Hodge": ["Geometria algébrica", "Cohomologia", "Ciclos algébricos", "Teoria de motivos"],
            "BSD": ["Curvas elípticas", "Funções L", "Grupos de Selmer", "Invariantes aritméticos"],
            "YM": ["Teoria de calibre", "Reconstrução quântica", "Limite contínuo", "Gap espectral"]}}
FUND = ["Álgebra de indeterminações MCNF", "Teoria dos conjuntos e infinito", "Lógica e metamatemática", "Análise real e complexa",
        "Geometria e topologia", "Sistemas dinâmicos e Collatz", "Aritmética generalizada", "Semântica de operadores e classes numéricas"]
INFRA = ["Integração entre repositórios", "Compatibilidade Lean/Mathlib", "Tradução entre provadores", "Aritmética exata e intervalar",
         "Computação simbólica", "Otimização de CI", "Descoberta de dependências", "Segurança e isolamento", "Índice global de teoremas"]
FIS = ["Mecânica quântica", "Relatividade geral", "Cosmologia", "Singularidades gravitacionais", "Computação quântica", "Teoria de campos", "Validação dimensional"]
RESTO = ["Linguística comparativa", "Escrita harappiana", "Fonologia", "Gramáticas formais", "Filologia", "Engenharia naval", "Sistemas energéticos",
         "Engenharia circular", "Arquitetura e urbanismo", "Simulação estrutural", "Iluminação cênica", "Acústica", "Show control", "Direção técnica",
         "Dramaturgia", "Biologia computacional", "Cognição", "Educação e humanidades"]

def indice_teoremas():
    ns = collections.Counter(); n = 0
    for l in open(os.path.join(RAIZ, "audits/auditoria_axiomas.tsv"), encoding="utf-8"):
        p = l.rstrip("\n").split("\t")
        if len(p) >= 4 and p[0] == "TEOREMA":
            n += 1; ns[".".join(p[2].split(".")[:2])] += 1
    return {"teoremas_no_tsv": n, "top_namespaces": ns.most_common(15), "escopo": "apenas este repositório; os 262 repositórios não foram auditados"}

def main():
    R = []
    R += [{"id": f"W{i+1:02d}", "nome": x, "fase": "atual", "status": "contrato"} for i, x in enumerate(W)]
    R += [{"id": f"J{i+1:02d}", "nome": "Juiz: " + x, "fase": "atual", "status": "contrato"} for i, x in enumerate(JU)]
    exe = {"A01-A07": "frente", "A10": "x", "A15": "x", "A16": "x", "A18": "x", "A19": "x", "A20": "x", "A21": "x", "A30": "x", "A31": "x", "A36": "x", "A37": "x", "A39": "x"}
    ex = {1, 2, 3, 4, 5, 6, 7, 10, 15, 16, 18, 19, 20, 21, 30, 31, 36, 37, 39}
    for i in range(1, 43): R.append({"id": f"A{i:02d}", "nome": f"equipe21/42 #{i}", "fase": "atual", "status": "executavel" if i in ex else "proposta"})
    k = 43; fase = {}
    for linha, ns in NOVOS["linhas"].items():
        for x in ns: R.append({"id": f"A{k}", "nome": f"{linha}: {x}", "fase": "linhas", "status": "proposta"}); k += 1
    for x in INFRA: R.append({"id": f"A{k}", "nome": x, "fase": "infraestrutura", "status": "executavel" if x.startswith("Índice") else "proposta"}); k += 1
    for x in FUND: R.append({"id": f"A{k}", "nome": x, "fase": "fundações", "status": "proposta"}); k += 1
    for x in FIS: R.append({"id": f"A{k}", "nome": x, "fase": "física matemática", "status": "proposta"}); k += 1
    for x in RESTO: R.append({"id": f"A{k}", "nome": x, "fase": "demais disciplinas", "status": "adiado_fora_de_escopo"}); k += 1
    ids = [r["id"] for r in R]; assert len(ids) == len(set(ids)), "id duplicado"
    c = collections.Counter(r["status"] for r in R)
    out = {"total": len(R), "por_status": dict(c), "agentes": R, "A75_indice": indice_teoremas(),
           "aviso": "registro não é execução; nenhum agente resolve conjectura; autoridade = kernel"}
    json.dump(out, open(os.path.join(AQUI, "registro_agentes.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(out["total"], out["por_status"]); print(out["A75_indice"])
if __name__ == "__main__":
    main()
