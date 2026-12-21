#!/usr/bin/env python3
"""Shanti Draconis, comando de arquiteto: roda o auditor e todos os agentes com executor.

Uso (de dentro de atk-kernel/):
  node mcnf/shanti_director.mjs arquiteto [repositorio.git ...]

Tudo roda numa CÓPIA descartável de atk-kernel; nenhum arquivo versionado é alterado.
Os registros são regenerados antes de os agentes SDX os lerem. Com repositórios Git, também
varre todas as branches (closure.varrer) e monta o grafo de nós (nos.py). Nenhum Lean é executado aqui e nada certifica:
o estado vem de scripts/universal_green.py.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile

AQUI = os.path.dirname(os.path.abspath(__file__))
RAIZ = os.path.dirname(AQUI)

# ordem: primeiro quem regenera registros, depois quem os consome
PYTHON = ["gerar_registro", "agente_mcnf", "agente_provador", "agente_juiz", "agentes_equipe", "agentes21",
          "agentes42", "registro_agentes", "agente_certificador", "frontier_agents", "frontier_exact", "conexoes"]
NODE = [["agentes_pesquisa.mjs", "plan"], ["director_team.mjs", "plan"], ["director_team.mjs", "probe"],
        ["root_agents.mjs"], ["terminal_agents.mjs"]]


def main(repos):
    repos = [os.path.abspath(r) for r in repos]
    gitdir = subprocess.run(["git", "rev-parse", "--absolute-git-dir"], cwd=RAIZ,
                            capture_output=True, text=True).stdout.strip()
    with tempfile.TemporaryDirectory(prefix="arquiteto-") as tmp:
        copia = os.path.join(tmp, "atk-kernel")
        shutil.copytree(RAIZ, copia, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        # GIT_WORK_TREE aponta para a cópia: os agentes que conferem `git status` de ATK/ e scripts/ veem a cópia
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        if gitdir:
            env.update(GIT_DIR=gitdir, GIT_WORK_TREE=tmp)

        def rodar(cmd):
            try:
                return subprocess.run(cmd, cwd=copia, env=env, capture_output=True, text=True, timeout=600)
            except (OSError, subprocess.TimeoutExpired) as e:
                return subprocess.CompletedProcess(cmd, 99, "", str(e))

        exec_ = {}
        for a in PYTHON:
            r = rodar([sys.executable, os.path.join("mcnf", a + ".py")])
            exec_[a] = r.returncode
        for c in NODE:
            exec_[" ".join(c)] = rodar(["node", os.path.join("mcnf", c[0])] + c[1:]).returncode

        ug = rodar([sys.executable, "scripts/universal_green.py"])
        auditor = json.loads(ug.stdout.strip().splitlines()[-1]) if ug.returncode == 0 else {"erro": ug.stderr[-400:]}
        est = rodar([sys.executable, "mcnf/agentes_raiz.py"])
        estado = json.loads(est.stdout) if est.returncode == 0 else {"erro": est.stderr[-400:]}
        exec_["universal_green"], exec_["agentes_raiz"] = ug.returncode, est.returncode
        d = rodar(["node", "mcnf/director_team.mjs", "plan"])
        fila = {}
        if d.returncode == 0:
            for j in json.loads(d.stdout)["jobs"]:
                fila[j["state"]] = fila.get(j["state"], 0) + 1

    sys.path.insert(0, AQUI)
    import closure
    varredura = []
    for repo in repos:
        try:
            ramos, versoes, achados, _ = closure.varrer(repo)
            varredura.append({"repo": os.path.basename(repo), "ramos": len(ramos), "versoes_lean": versoes,
                              "candidatos": [{k: a[k] for k in ("linha", "papel", "teorema", "arquivo", "ramo",
                                                                "sorry_ou_axiom", "usa_axioma")} for a in achados]})
        except Exception as e:  # repositório sem .lean ou ilegível: registrar e seguir
            refs = subprocess.run(["git", "-C", repo, "for-each-ref", "--format=%(refname:short)", "refs/heads"],
                                  capture_output=True, text=True).stdout.split()
            tem_lean = any(p.endswith(".lean") for r in refs for p in subprocess.run(
                ["git", "-C", repo, "ls-tree", "-r", "--name-only", r], capture_output=True, text=True).stdout.split("\n"))
            varredura.append({"repo": os.path.basename(repo), "ramos": len(refs), "sem_lean": True} if not tem_lean
                             else {"repo": os.path.basename(repo), "erro": type(e).__name__, "detalhe": str(e)[:200]})

    grafo = None
    if repos:
        import nos
        g = nos.analisar(repos)
        linhas = ("RH", "Beal", "NS", "PNP", "Hodge", "BSD", "YM")
        grafo = {"arquivos_lean_distintos": g["arquivos"], "por_linha": {l: {
            "sem_argumentos": sum(x["linha"] == l for x in g["diretos"]),
            "rotas_fechaveis": sum(x["linha"] == l for x in g["fechaveis"]),
            "fechaveis_sem_prova_externa": sum(x["linha"] == l and not x["depende_de_prova_externa"] for x in g["fechaveis"]),
            "rotas_com_uma_premissa_aberta": sum(x["linha"] == l for x in g["uma_aberta"])} for l in linhas},
            "detalhe": g}
    falhas = sorted(a for a, c in exec_.items() if c)
    print(json.dumps({"arquiteto": "SHANTI DRACONIS", "auditor": auditor, "plano": estado.get("FINAL_ROOT_TRUE"),
                      "portoes": estado.get("FINAL_ROOT_GREEN"), "fechamento": estado.get("CLOSED_MATH_TRUE"),
                      "executados": len(exec_), "falhas": falhas,
                      "pacotes_sem_executor_de_IA": fila, "varredura": varredura, "nos": grafo,
                      "lean_executado": False, "certificado_emitido": False}, ensure_ascii=False, indent=1))
    return 1 if falhas else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
