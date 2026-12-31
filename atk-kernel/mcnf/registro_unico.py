#!/usr/bin/env python3
"""Registro único de estados do M-Core (esquema `mcore.registro.v1`). Nada é digitado: tudo sai dos arquivos.

Junta, num só lugar e sem apagar a origem, os estados que hoje vivem em registros diferentes:
  scripts/obligations.json        estado declarado por obrigação (vocabulário antigo)
  scripts/terminal_gates.json     linhas, portões, produtores e refutações
  mcnf/registro_calculado.json    vetor proved por linha (gerar_registro.py)
  audits/status_calculado.json    leitura do auditor (22/10)
  audits/auditoria_axiomas.tsv    resultado de kernel JÁ EXISTENTE por teorema (não recompila)
  audits/provenance.json          sha256 de cada fonte auditada (o resultado só vale se a fonte não mudou)
  ../registro/KERNEL_DELTA.json   resultado do gate por módulo, com #print axioms; vale se arquivo, fecho e pins
                                  no commit compilado são idênticos aos de hoje
  execução da composição          rotas internas, premissas abertas e falsos fechamentos (composicao.py)
  índice público (opcional)       Obligations/certification/*.json de -m-core-mathematical-core

Saída em registro/ (raiz do repositório). Regras:
  * nenhum valor nulo: cada ausência é um estado nomeado (OPEN_MATH, PARAMETER_UNRESOLVED, WITNESS_REQUIRED,
    PROOF_REQUIRED, VERIFICATION_REQUIRED, REFUTED, VERIFIED, CLOSED_MATH) e a Falta parametrizada diz o que falta;
  * VERIFIED só com resultado de kernel existente (TSV) para o teorema-prova, axiomas ⊆ {propext,
    Classical.choice, Quot.sound}; CLOSED_MATH só pelo portão ATK.ClosedMathGate.closed_math (hoje ausente);
  * prova externa (fora do ShantiDraconis) nunca fecha obrigação: fica em evidência marcada `externa`.

uso (de atk-kernel/): python3 -I mcnf/registro_unico.py --composicao EXEC.json [--repos DIR] [--indice-publico REPO.git]
"""
import argparse
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys

AQUI = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, AQUI)  # `python3 -I` não põe a pasta do script no sys.path
import vetor_estrutural  # noqa: E402  (Lei de Integridade Vetorial: vetor ao lado de cada lacuna)
RAIZ = os.path.dirname(AQUI)
REPO = os.path.dirname(RAIZ)
SAIDA = os.path.join(REPO, "registro")
PADRAO = {"propext", "Classical.choice", "Quot.sound"}
ESTADOS = ["OPEN_MATH", "PARAMETER_UNRESOLVED", "WITNESS_REQUIRED", "PROOF_REQUIRED", "VERIFICATION_REQUIRED",
           "REFUTED", "VERIFIED", "CLOSED_MATH", "VERIFIED_EXTERNAL"]
# vetor V/F/C/N (verdadeiro, falso, coexistente, nada) de cada estado, nas regras do Veritas (convergencia.py):
# só prova no kernel dá 100; parcial/publicado dá 50; aberto dá 0; refutado dá falso 100.
VETOR = {"CLOSED_MATH": (100, 0), "VERIFIED": (100, 0), "VERIFICATION_REQUIRED": (50, 0), "PROOF_REQUIRED": (50, 0),
         "WITNESS_REQUIRED": (0, 0), "PARAMETER_UNRESOLVED": (0, 0), "OPEN_MATH": (0, 0), "REFUTED": (0, 100),
         # certificado Lean externo (outro kernel/Mathlib, decisão do titular de 23/12): não é prova neste kernel
         "VERIFIED_EXTERNAL": (50, 0)}
# Classificação do FINAL_ROOT (FINAL_ROOT.auditoria.json, hipoteses_que_faltam): o estado de uma obrigação cujo
# enunciado Lean é uma hipótese classificada lá segue a classificação, com estas condições:
#   CLOSED_MATH       só se estado_kernel = "PROVADA: X", X é a prova designada e a evidência de kernel de X está OK
#                     com fonte e fecho inalterados (o mesmo teste de VERIFIED);
#   VERIFIED_EXTERNAL só a partir de um estado aberto (nunca rebaixa VERIFIED/CLOSED_MATH) e com CertValid falso.
AUDITORIA_FR = "FINAL_ROOT/FINAL_ROOT.auditoria.json"
DECLARADO = {"PROVADA_NO_KERNEL": "VERIFIED", "CLOSED": "VERIFIED", "PARCIAL_NO_MODELO_DO_LANE": "PROOF_REQUIRED",
             "PARTE_DO_POSTO_NO_KERNEL": "PROOF_REQUIRED", "PUBLICADA_NAO_FORMALIZADA": "PROOF_REQUIRED",
             "OPEN_MATH": "OPEN_MATH", "OPEN_BRIDGE": "PROOF_REQUIRED", "NAO_EXISTE_NA_MATHLIB": "PARAMETER_UNRESOLVED"}
# Original Lean constructor now takes 12 inputs. B3 and MW still have
# historically tracked obligations, but are supplied by theorem terms.
LACUNAS = [("rh", "O1m"), ("beal", "O2"), ("nsO3", "O3"), ("pnp", "O4"), ("modularidade", "Mod"),
           ("bsdB6", "B6"), ("bsdO6", "O6"), ("bsdO7", "O7"), ("hodgeB5", "B5"),
           ("hodgeO5", "O5"), ("ymB7", "B7"), ("ymO8", "O8")]
PROVAS_INTERNAS_LACUNAS = {
    "nsB3": ("B3", "ATK.NSCriterio.criterio"),
    "mordellWeil": ("MW", "ATK.MordellWeilGeral.mordellWeil"),
}
# Expected proof type, never an assigned residual value.
FRONTEIRAS_LACUNAS = {
    "rh": ("zero_qualificado", "cardinal", "ATK.Termos.RH.offLineDefect"),
    "beal": ("zero_qualificado", "diofantine", "ATK.Conditional.Beal.BealConjecture"),
    "nsO3": ("finito_uniforme", "energetic", "ATK.Conditional.NavierStokes.enstrophySup"),
    "pnp": ("exclusao_universal", "computational", "ATK.Termos.PNP.produtorO4"),
    "bsdO6": ("zero_qualificado", "arithmeticRank", "ATK.Conditional.BSD.RankOpen"),
    "hodgeO5": ("zero_qualificado", "algebraicCycle", "ATK.Conditional.Hodge.middleDefect"),
    "ymO8": ("margem_positiva", "spectral", "ATK.Conditional.YangMills.clusterRateMargin"),
}

def fronteira_lacuna(campo):
    tipo, classe, expressao = FRONTEIRAS_LACUNAS.get(campo, ("termo_de_prova", "proposicional", campo))
    return {"tipo_exigido": tipo, "classe": classe, "expressao": expressao,
            "natureza": "especificacao_do_tipo_nao_prova"}

EXTRAS = {"Mod": {"problem": "BSD", "kind": "PONTE", "lean": "ATK.LigacaoBSD.Modularidade",
                  "ref": "Wiles 1995; Taylor–Wiles 1995; Breuil–Conrad–Diamond–Taylor 2001 (publicado)"},
          "MW": {"problem": "BSD", "kind": "PONTE", "lean": "ATK.LigacaoBSD.MordellWeil",
                 "ref": "Mordell 1922; Weil 1929 (publicado)",
                 # prova interna: ATK/MordellWeilGeral.lean (TSV OK; Railway 184dfd06 e fd533976 em 976198e)
                 "status": "PROVADA_NO_KERNEL", "proof_theorem": "ATK.MordellWeilGeral.mordellWeil"}}


IMPORT_QUALQUER = re.compile(r"^import\s+(\S+)", re.M)
# linha -> (certificado de ATK/ClosedMathRotas.lean, rota por lacunas, obrigações dos campos dessa rota)
ROTAS_POR_LINHA = {
    "RH": ("ATK.ClosedMathRotas.CertRH", "ATK.ClosedMathRotas.rota_lacuna_rh", ["O1"]),
    "Beal": ("ATK.ClosedMathRotas.CertBeal", "ATK.ClosedMathRotas.rota_lacuna_beal", ["O2"]),
    "NS": ("ATK.ClosedMathRotas.CertNS", "ATK.ClosedMathRotas.rota_lacuna_ns", ["B3", "O3"]),
    "PNP": ("ATK.ClosedMathRotas.CertPNP", "ATK.ClosedMathRotas.rota_lacuna_pnp", ["O4"]),
    "BSD": ("ATK.ClosedMathRotas.CertBSD", "ATK.ClosedMathRotas.rota_lacuna_bsd_sem_mw", ["Mod", "B6", "O6", "O7"]),
    "Hodge": ("ATK.ClosedMathRotas.CertHodge", "ATK.ClosedMathRotas.rota_lacuna_hodge", ["B5", "O5"]),
    "YM": ("ATK.ClosedMathRotas.CertYM", "ATK.ClosedMathRotas.rota_lacuna_ym", ["B7", "O8"]),
}


def ler(rel):
    return json.load(open(os.path.join(RAIZ, rel), encoding="utf-8"))


def blob(caminho):
    """sha1 de blob do git (o mesmo que `git hash-object`) do arquivo como está no disco."""
    dados = open(caminho, "rb").read()
    return hashlib.sha1(b"blob %d\0" % len(dados) + dados).hexdigest()


def sha256(caminho):
    return hashlib.sha256(open(caminho, "rb").read()).hexdigest()


def fonte(rel):
    p = os.path.join(RAIZ, rel) if not rel.startswith("/") else rel
    return {"arquivo": os.path.relpath(p, REPO), "blob": blob(p)}


def vetor(estado):
    pro, contra = VETOR[estado]
    c = min(pro, contra)
    return {"verdadeiro": pro - c, "falso": contra - c, "coexistente": c, "nada": 100 - max(pro, contra)}


def kernel_tsv():
    out = {}
    for l in open(os.path.join(RAIZ, "audits/auditoria_axiomas.tsv"), encoding="utf-8"):
        p = l.rstrip("\n").split("\t")
        if len(p) >= 4 and p[0] == "TEOREMA":
            out[p[2]] = (p[1], [a.strip() for a in p[3].strip("[]").split(",") if a.strip()])
    return out


def modulo_de(nome, prov):
    """Arquivo auditado que declara `nome` (pelo namespace), quando dá para dizer."""
    partes = nome.split(".")
    for i in range(len(partes) - 1, 0, -1):
        cand = "/".join(partes[:i]) + ".lean"
        if cand in prov:
            return cand
    return ""


IMPORT = re.compile(r"^import\s+(ATK(?:\.[\w']+)+)", re.M)


def fecho_imports(arq):
    """Arquivos ATK alcançados por import a partir de `arq` (incluído), lidos do disco."""
    vistos, pilha = set(), [arq]
    while pilha:
        a = pilha.pop()
        if a in vistos:
            continue
        vistos.add(a)
        caminho = os.path.join(RAIZ, a)
        if os.path.exists(caminho):
            for m in IMPORT.findall(open(caminho, encoding="utf-8").read()):
                pilha.append(m.replace(".", "/") + ".lean")
    return sorted(vistos)


def evidencia_kernel(nomes, tsv, prov, designado=""):
    """Resultado de kernel gravado por teorema. Vale só se o arquivo que declara E todo o seu fecho de imports
    ATK têm hoje o sha256 auditado em provenance.json (fonte e dependências inalteradas)."""
    ev = []
    for n in nomes:
        if n not in tsv:
            continue
        ok, ax = tsv[n]
        arq = modulo_de(n, prov)
        fecho = fecho_imports(arq) if arq else []
        mudados = [f for f in fecho if not os.path.exists(os.path.join(RAIZ, f))
                   or prov.get(f) != sha256(os.path.join(RAIZ, f))]
        atual = sha256(os.path.join(RAIZ, arq)) if arq and os.path.exists(os.path.join(RAIZ, arq)) else ""
        ev.append({"teorema": n, "designado": n == designado, "resultado_kernel": ok, "axiomas": ax,
                   "axiomas_padrao": set(ax) <= PADRAO,
                   "arquivo": arq or "nao_localizado_pelo_namespace",
                   "sha256_auditado": prov.get(arq, "nao_registrado"), "sha256_atual": atual or "nao_localizado",
                   "fecho_imports": len(fecho), "fecho_alterado_ou_nao_auditado": mudados[:10],
                   "fonte_inalterada": bool(arq) and not mudados,
                   "registro": "atk-kernel/audits/auditoria_axiomas.tsv"})
    return ev


_ARVORES = {}


def _arvore(commit):
    """blobs de atk-kernel/ em `commit` (caminho relativo a atk-kernel/ -> sha1 do blob)."""
    if commit not in _ARVORES:
        r = subprocess.run(["git", "-C", REPO, "ls-tree", "-r", commit, "--", "atk-kernel"],
                           capture_output=True, text=True)
        _ARVORES[commit] = {l.split("\t")[1][len("atk-kernel/"):]: l.split()[2]
                            for l in r.stdout.splitlines()} if r.returncode == 0 else None
    return _ARVORES[commit]


def _pin_lakefile(texto):
    t = "\n".join(l for l in texto.splitlines() if l.strip() and not l.lstrip().startswith("#"))
    # bibliotecas que não são o ATK só acrescentam alvos (mesma regra de gate/gerar_delta.py)
    return re.sub(r'\[\[lean_lib\]\]\s*name\s*=\s*"(?!ATK")[^"\n]+"(?:\s*(?!\[\[)[^\n]*)*?\s*(?=\[\[|\Z)', "",
                  t).strip()


def _pins_iguais(commit):
    for p in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        r = subprocess.run(["git", "-C", REPO, "show", f"{commit}:atk-kernel/{p}"], capture_output=True, text=True)
        atual = open(os.path.join(RAIZ, p), encoding="utf-8").read()
        if r.returncode or (_pin_lakefile(r.stdout) != _pin_lakefile(atual) if p == "lakefile.toml"
                            else r.stdout != atual):
            return False
    return True


def evidencia_delta(nomes, designado=""):
    """Resultado do kernel gravado pelo gate (registro/KERNEL_DELTA.json, com #print axioms por declaração).
    Vale só se, no commit em que o módulo compilou, o arquivo, todo o fecho de imports ATK e os pins são
    idênticos aos de hoje: o kernel aceitou exatamente esta fonte com estas dependências."""
    caminho = os.path.join(REPO, "registro", "KERNEL_DELTA.json")
    if not os.path.exists(caminho):
        return []
    mods = json.load(open(caminho, encoding="utf-8"))["modulos"]
    ev = []
    for n in nomes:
        for m, r in sorted(mods.items()):
            if n not in r.get("axiomas", {}) or r.get("estado") != "COMPILADO":
                continue
            arq = m.replace(".", "/") + ".lean"
            c = r.get("commit_fonte", "")
            antes = _arvore(c) if re.fullmatch(r"[0-9a-f]{40}", c) else None
            fecho = fecho_imports(arq)
            if antes is None:
                mudados = ["commit_fonte_ausente"]
            else:
                mudados = [f for f in fecho if not os.path.exists(os.path.join(RAIZ, f))
                           or antes.get(f) != blob(os.path.join(RAIZ, f))]
                if not _pins_iguais(c):
                    mudados.append("pins")
            ax = r["axiomas"][n]
            ev.append({"teorema": n, "designado": n == designado,
                       "resultado_kernel": "OK" if r.get("compilou") and r.get("auditoria_ok") else "FALHOU",
                       "axiomas": ax, "axiomas_padrao": set(ax) <= PADRAO, "arquivo": arq,
                       "sha256_auditado": r.get("sha256", "nao_registrado"),
                       "sha256_atual": sha256(os.path.join(RAIZ, arq)) if os.path.exists(os.path.join(RAIZ, arq))
                       else "nao_localizado",
                       "fecho_imports": len(fecho), "fecho_alterado_ou_nao_auditado": mudados[:10],
                       "fonte_inalterada": not mudados, "commit_compilado": c,
                       "registro": "registro/KERNEL_DELTA.json"})
    return ev


def git(repo, *a):
    r = subprocess.run(["git", "-C", repo, *a], capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else ""


def localizar(dir_repos, repo, ramo, arquivo):
    """commit da ponta do ramo, data, e blob do arquivo nesse commit (proveniência com SHA)."""
    if not dir_repos:
        return {}
    d = os.path.join(dir_repos, repo if repo.endswith(".git") else repo + ".git")
    if not os.path.isdir(d):
        return {}
    c = git(d, "rev-parse", "refs/heads/" + ramo)
    b = git(d, "rev-parse", f"{c}:{arquivo}") if c else ""
    data = git(d, "show", "-s", "--format=%cI", c) if c else ""
    return {k: v for k, v in (("commit", c), ("blob", b), ("data_commit", data)) if v}


def rotas(comp, linha, papel_ids, dir_repos, lim=6):
    x = comp["por_linha"].get(linha, {})
    out = []
    for r in x.get("melhores_rotas", []):
        if not set(r.get("papel", [])) & set(papel_ids):
            continue
        item = {"teorema": r["teorema"], "repo": r["repo"].removesuffix(".git"), "ramo": r["ramo"],
                "arquivo": r["arquivo"], "alvo": r["alvo"], "papel": r["papel"],
                "premissas_abertas": [a["premissa"] for a in r["abertas"]], "n_abertas": r["n_abertas"],
                "estado": "PROOF_REQUIRED", "verificado_pelo_kernel": False}
        item.update(localizar(dir_repos, r["repo"], r["ramo"], r["arquivo"]))
        out.append(item)
        if len(out) >= lim:
            break
    return out


def refutacoes(gate, dir_repos, lim=8):
    """Declarações nas branches cujo enunciado é a refutação da linha (`¬ Enunciado`), com e sem hipóteses."""
    alvo = gate.get("refutation_statement", "")
    raiz = gate.get("statement", "")
    out = []
    if not (dir_repos and raiz):
        return out
    nome = re.escape(raiz.split(".")[-1])
    padrao = r"^\s*(theorem|lemma)\s+\S+.*¬\s*\(?\s*(_root_\.)?([\w.]*\.)?" + nome + r"\b"
    conclusao = re.compile(r"^¬\s*\(?\s*(_root_\.)?([\w.]*\.)?" + nome + r"\)?\s*(:=|$)")
    for repo in sorted(os.listdir(dir_repos)):
        d = os.path.join(dir_repos, repo)
        ramos = git(d, "for-each-ref", "--format=%(refname:short)", "refs/heads").split()
        if not ramos:
            continue
        r = subprocess.run(["git", "-C", d, "grep", "-n", "-I", "-E", padrao, *ramos, "--", "*.lean"],
                           capture_output=True, text=True)
        vistos = set()
        for ln in r.stdout.splitlines():
            ramo, arq, num, txt = ln.split(":", 3)
            # conclusão = o que vem depois do ':' de nível 0 (o resto são binders/hipóteses)
            prof, corte = 0, -1
            for j, ch in enumerate(txt):
                if ch in "([{⦃⟨":
                    prof += 1
                elif ch in ")]}⦄⟩":
                    prof -= 1
                elif ch == ":" and prof == 0 and not txt.startswith(":=", j):
                    corte = j
                    break
            if corte < 0 or not conclusao.match(txt[corte + 1:].strip()) or (arq, txt) in vistos:
                continue
            vistos.add((arq, txt))
            com_hip = bool(re.search(r"[({\[⦃]", txt[:corte]))
            item = {"repo": repo.removesuffix(".git"), "ramo": ramo, "arquivo": arq, "linha": int(num),
                    "declaracao": txt.strip()[:200], "com_hipoteses": com_hip,
                    "estado": "PROOF_REQUIRED" if com_hip else "VERIFICATION_REQUIRED", "verificado_pelo_kernel": False}
            item.update(localizar(dir_repos, repo, ramo, arq))
            out.append(item)
            if len(out) >= lim:
                return out
    return out or [{"repo": "M-Core", "ramo": "main", "arquivo": "atk-kernel/" + gate.get("refutation_gate_file", ""),
                    "declaracao": alvo, "estado": "WITNESS_REQUIRED", "verificado_pelo_kernel": False}]


FR_JSON = "FINAL_ROOT/FINAL_ROOT.json"


def fechamentos_por_teorema(tsv, prov):
    """CLOSED_MATH unificado pela identidade do teorema (não pela fusão das classificações): cada teorema que um índice do
    FINAL_ROOT dá como CLOSED_MATH aparece uma vez, com todos os papéis que tem em cada índice (elo de FINAL_ROOT.json,
    hipótese descarregada de FINAL_ROOT.auditoria.json) e o resultado do kernel (auditoria_axiomas.tsv)."""
    itens = {}
    if os.path.exists(os.path.join(RAIZ, FR_JSON)):
        fr = ler(FR_JSON)
        por_nome = {e["nome"]: e for e in fr.get("elos", [])}
        for e in fr.get("elos", []):
            if e.get("estado") != "CLOSED_MATH":
                continue
            # elo que nomeia uma hipótese (ex.: RH_Edrei) tem como teorema o primeiro suporte que o kernel aceitou
            t = e["nome"] if e["nome"] in tsv else next((x for x in e.get("suporte", []) if x in tsv), e["nome"])
            itens.setdefault(t, {"papeis": []})["papeis"].append(
                {"indice": "atk-kernel/" + FR_JSON, "papel": "elo", "id": e["id"], "nome_do_elo": e["nome"],
                 "problema": e.get("problema", "GLOBAL"), "funcao": e.get("papel", "sem_papel"), "estado": "CLOSED_MATH"})
    if os.path.exists(os.path.join(RAIZ, AUDITORIA_FR)):
        for h, d in ler(AUDITORIA_FR).get("hipoteses_que_faltam", {}).items():
            ek = str(d.get("estado_kernel", ""))
            if d.get("estado_classe") != "CLOSED_MATH" or not ek.startswith("PROVADA: "):
                continue
            t = ek.split("PROVADA: ")[1].split()[0]
            itens.setdefault(t, {"papeis": []})["papeis"].append(
                {"indice": "atk-kernel/" + AUDITORIA_FR, "papel": "hipotese_descarregada", "hipotese": h,
                 "classe": d.get("classe", "sem_classe"), "usada_por": len(d.get("usada_por", [])), "estado": "CLOSED_MATH"})
    out = []
    for t, x in sorted(itens.items()):
        ok, ax = tsv.get(t, ("AUSENTE_DO_TSV", []))
        curto, ns = t.split(".")[-1], ".".join(t.split(".")[:-1])

        def achar(a):
            if a and os.path.exists(os.path.join(RAIZ, a)):
                for i, l in enumerate(open(os.path.join(RAIZ, a), encoding="utf-8"), 1):
                    if re.match(rf"\s*(theorem|lemma)\s+{re.escape(curto)}\b", l):
                        return i
            return 0
        arq = modulo_de(t, prov)
        linha = achar(arq)
        if not linha:  # namespace sem arquivo homônimo (ex.: ATK.ZeroClasses.RvM em RiemannVonMangoldt.lean)
            for a in sorted(prov):
                if a.startswith("ATK/") and f"namespace {ns}" in open(os.path.join(RAIZ, a), encoding="utf-8").read():
                    if achar(a):
                        arq, linha = a, achar(a)
                        break
        commit = "sem_git"
        try:
            commit = subprocess.run(["git", "-C", REPO, "log", "-1", "--format=%h", "--", os.path.join("atk-kernel", arq)],
                                    capture_output=True, text=True, timeout=20).stdout.strip() or "sem_git"
        except (OSError, subprocess.SubprocessError):
            pass
        problemas = sorted({p.get("problema") for p in x["papeis"] if p.get("problema")} |
                           {linha_de_hipotese(p["hipotese"]) for p in x["papeis"] if p["papel"] == "hipotese_descarregada"})
        out.append({"teorema": t, "problemas": problemas, "papeis": x["papeis"],
                    "nos_dois_indices": len({p["papel"] for p in x["papeis"]}) == 2,
                    "kernel": ok, "axiomas": ax, "axiomas_padrao": set(ax) <= PADRAO,
                    "arquivo": "atk-kernel/" + arq if arq else "nao_localizado_pelo_namespace", "linha": linha,
                    "ultimo_commit_do_arquivo": commit})
    return out


def linha_de_hipotese(h):
    for chave, prob in (("BSD", "BSD"), ("MordellWeil", "BSD"), ("PNP", "PNP"), ("Transcod", "PNP"), ("NS", "NS"),
                        ("Beal", "Beal"), ("Hodge", "Hodge"), ("YM", "YM")):
        if chave in h:
            return prob
    return "RH"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--composicao", required=True)
    ap.add_argument("--repos", default="")
    ap.add_argument("--indice-publico", default="")
    a = ap.parse_args()

    gates = ler("scripts/terminal_gates.json")
    obls = ler("scripts/obligations.json")
    rc = ler("mcnf/registro_calculado.json")
    sc = ler("audits/status_calculado.json")
    prov = ler("audits/provenance.json")["files"]
    tsv = kernel_tsv()
    hip_fr = ler(AUDITORIA_FR).get("hipoteses_que_faltam", {}) if os.path.exists(os.path.join(RAIZ, AUDITORIA_FR)) else {}
    comp = json.load(open(a.composicao, encoding="utf-8"))
    reg = {o["id"]: o for o in obls["obligations"]}
    reg.update({k: dict(v, id=k, status=v.get("status", "PUBLICADA_NAO_FORMALIZADA"), fora_de_obligations_json=True)
                for k, v in EXTRAS.items()})
    linha_de, papel_de, gate_de = {}, {}, {}
    for g in gates["lines"]:
        gate_de[g["id"]] = g
        for campo, papel in (("bridges", "ponte"), ("obligations", "produtor"), ("linking", "ligacao")):
            v = g.get(campo) or []
            for i in (v if isinstance(v, list) else [v]):
                linha_de.setdefault(i, g["id"])
                papel_de[i] = papel
    linha_de.update({"Mod": "BSD", "MW": "BSD", "O1": "RH", "B9": "RH", "B10": "RH", "B2": "Beal", "B8": "Beal",
                     "O7": "BSD", "O6": "BSD"})
    indice = {}
    if a.indice_publico:
        cab = git(a.indice_publico, "rev-parse", "refs/heads/main")
        for ln in git(a.indice_publico, "ls-tree", "--name-only", cab, "Obligations/certification/").splitlines():
            if ln.endswith(".json") and not ln.endswith("index.json"):
                try:
                    d = json.loads(git(a.indice_publico, "show", f"{cab}:{ln}"))
                    indice[d["id"]] = {"status": d.get("status", ""), "repo": "-m-core-mathematical-core",
                                       "arquivo": ln, "commit": cab}
                except (ValueError, KeyError):
                    pass
    rc_linhas = {l.get("linha", l.get("id", "")): l for l in rc.get("linhas", [])}
    sc_linhas = {l["linha"]: l for l in sc.get("linhas", [])}

    obrigacoes = {}
    for oid, o in reg.items():
        linha = linha_de.get(oid, o.get("problem", ""))
        nomes = [o[k] for k in ("proof_theorem", "fidelity_theorem") if o.get(k)]
        nomes += re.findall(r"\bATK(?:\.[\w']+)+", o.get("proof", ""))
        des = o.get("proof_theorem", o.get("fidelity_theorem", ""))
        ev = evidencia_kernel(list(dict.fromkeys(nomes)), tsv, prov, des)
        ev += evidencia_delta(list(dict.fromkeys(nomes)), des)
        decl = DECLARADO.get(o["status"], "VERIFICATION_REQUIRED")
        # só a prova designada (proof_theorem; nas ligações, fidelity_theorem se não houver) certifica;
        # os demais teoremas ficam como evidência auxiliar
        ok_kernel = any(e["designado"] and e["resultado_kernel"] == "OK" and e["axiomas_padrao"]
                        and e["fonte_inalterada"] for e in ev)
        if decl == "VERIFIED" and not ok_kernel:
            decl = "VERIFICATION_REQUIRED"
        hfr = hip_fr.get(o.get("lean", oid).split()[0], {})
        classe_fr = hfr.get("estado_classe", "")
        if classe_fr == "CLOSED_MATH" and ok_kernel and str(hfr.get("estado_kernel", "")) == f"PROVADA: {des}":
            decl = "CLOSED_MATH"
        elif classe_fr == "VERIFIED_EXTERNAL" and decl not in ("VERIFIED", "CLOSED_MATH"):
            decl = "VERIFIED_EXTERNAL"
        ids_papel = [oid] + (["O1m"] if oid == "O1" else []) + (["enunciado"] if o.get("kind") == "ABERTA" else [])
        tp = rotas(comp, linha, ids_papel, a.repos) if o.get("kind") == "ABERTA" or decl != "VERIFIED" else []
        pecas = [p for p in comp["por_linha"].get(linha, {}).get("pecas_estabelecidas", []) if oid in p.get("papel", [])]
        historico = [{"fonte": "atk-kernel/scripts/obligations.json", "estado_declarado": o["status"],
                      "data_snapshot": obls.get("snapshot", {}).get("date", "nao_datado")}]
        if oid in indice:
            historico.append({"fonte": f"{indice[oid]['repo']}:{indice[oid]['arquivo']}",
                              "commit": indice[oid]["commit"], "estado_declarado": indice[oid]["status"]})
        certificado = (f"teorema sem hipóteses `{o.get('lean', oid)}` sobre o modelo genuíno, compilado pelo kernel "
                       "(Lean v4.35.0, Mathlib 56a0058), axiomas ⊆ {propext, Classical.choice, Quot.sound}, sem sorry, "
                       "julgado por atk-kernel/scripts/universal_green.py")
        obrigacoes[oid] = {
            "id": oid, "linha": linha, "papel": papel_de.get(oid, o.get("kind", "").lower()),
            "enunciado_lean": o.get("lean", oid), "referencia": o.get("ref", "sem_referencia"),
            "estado": decl, "vetor": vetor(decl), "estado_declarado_original": o["status"],
            "verificado_pelo_kernel": ok_kernel, "evidencia_kernel": ev,
            "classificacao_FINAL_ROOT": ({"arquivo": "atk-kernel/" + AUDITORIA_FR, "estado_classe": classe_fr,
                                          "estado_kernel": hfr.get("estado_kernel", "sem_estado_kernel")}
                                         if classe_fr else {"arquivo": "atk-kernel/" + AUDITORIA_FR,
                                                            "estado_classe": "nao_classificada"}),
            "CertValid": ok_kernel and decl in ("VERIFIED", "CLOSED_MATH"),
            "falta_parametrizada": {
                "C_contexto": {"linha": linha, "modelo": o.get("lean", oid)},
                "P_parametros": [p for p, _ in comp["por_linha"].get(linha, {}).get("premissas_abertas_mais_frequentes", [])[:5]]
                if decl != "VERIFIED" else [],
                "D_dependencias": [i for i, l in linha_de.items() if l == linha and i != oid],
                "S_solucoes_admissiveis": {"rotas_restantes_da_linha": comp["por_linha"].get(linha, {}).get("rotas_restantes", 0),
                                           "rotas_desta_obrigacao": len(tp)},
                "V_certificado_exigido": certificado,
                "O_objeto": o.get("lean", oid),
                "E_evidencias": {"kernel": len(ev), "pecas_estabelecidas_por_composicao": len(pecas),
                                 "pecas_externas": sum(1 for p in pecas if p.get("externa"))},
            },
            "tentativa_prova": tp,
            "tentativa_refutacao": [],
            "historico": historico,
        }
    for lid, g in gate_de.items():
        refs = refutacoes(g, a.repos)
        for oid in (g.get("obligations") or []):
            if oid in obrigacoes:
                obrigacoes[oid]["tentativa_refutacao"] = refs

    linhas = {}
    for lid, g in gate_de.items():
        pecas = [i for i, l in linha_de.items() if l == lid and i in obrigacoes]
        x = comp["por_linha"].get(lid, {})
        vs = [VETOR[obrigacoes[i]["estado"]] for i in pecas] or [(0, 0)]
        logico = (min(v[0] for v in vs), max(v[1] for v in vs))
        estado = "CLOSED_MATH" if False else ("WITNESS_REQUIRED" if logico[0] == 100 else "OPEN_MATH")
        linhas[lid] = {
            "id": lid, "problema": g.get("problem", lid), "enunciado": g.get("statement", lid),
            "portao": {"arquivo": "atk-kernel/" + g.get("gate_file", ""), "teorema": g.get("gate_theorem", ""),
                       "existe_no_main": os.path.exists(os.path.join(RAIZ, g.get("gate_file", "-")))},
            "portao_refutacao": {"arquivo": "atk-kernel/" + g.get("refutation_gate_file", ""),
                                 "enunciado": g.get("refutation_statement", "")},
            "pecas": pecas, "estado": estado,
            "vetor_logico": {"verdadeiro": logico[0], "falso": logico[1], "coexistente": min(logico),
                             "nada": 100 - max(logico)},
            "quantitativo": round(sum(v[0] for v in vs) / len(vs)),
            "residual": [i for i in pecas if obrigacoes[i]["estado"] not in ("VERIFIED", "CLOSED_MATH")],
            "composicao": {"fecha_sem_prova_externa": x.get("fecha_sem_prova_externa", False),
                           "fecha_so_com_prova_externa": x.get("fecha_com_prova_externa", False)
                           and not x.get("fecha_sem_prova_externa", False),
                           "rotas_restantes": x.get("rotas_restantes", 0)},
            "auditor_22_10": {k: v for k, v in sc_linhas.get(lid, {}).items() if v is not None},
            "distancia_proved": rc_linhas.get(lid, {}).get("distancia_proved", -1),
        }

    # Certificado por problema (ATK/ClosedMathRotas.lean): cada linha se certifica sozinha, por qualquer rota interna
    # aceita pelo kernel; os campos de Lacunas são uma rota suficiente entre outras, não exigência universal.
    externos = set(IMPORT_QUALQUER.findall(open(os.path.join(RAIZ, "ATKExterno.lean"), encoding="utf-8").read())) \
        if os.path.exists(os.path.join(RAIZ, "ATKExterno.lean")) else set()
    for lid, l in linhas.items():
        cert, rota_lac, campos = ROTAS_POR_LINHA.get(lid, ("", "", []))
        gt, garq = l["portao"]["teorema"], l["portao"]["arquivo"][len("atk-kernel/"):]
        ev = [e for e in evidencia_kernel([gt], tsv, prov, gt) + evidencia_delta([gt], gt) if e["designado"]] if gt else []
        texto = open(os.path.join(RAIZ, garq), encoding="utf-8").read() if garq and os.path.exists(os.path.join(RAIZ, garq)) else ""
        imps = IMPORT_QUALQUER.findall(texto)
        fora = sorted(i for i in imps if i in externos or not (i.startswith("ATK") or i.startswith("Mathlib")))
        ok_direta = any(e["resultado_kernel"] == "OK" and e["axiomas_padrao"] and e["fonte_inalterada"] for e in ev)
        estados_campos = {c: obrigacoes[c]["estado"] if c in obrigacoes else "OPEN_MATH" for c in campos}
        ok_lac = bool(campos) and all(v in ("VERIFIED", "CLOSED_MATH") for v in estados_campos.values())
        rotas_l = [{"tipo": "direta", "teorema": gt or "sem_portao", "arquivo_existe": bool(texto),
                  "imports_fora_do_nucleo": fora, "evidencia_kernel_ok": ok_direta,
                  "certifica": ok_direta and not fora},
                 {"tipo": "lacunas", "teorema": rota_lac or "sem_rota", "campos": estados_campos, "certifica": ok_lac}]
        quem = [r["tipo"] for r in rotas_l if r["certifica"]]
        l["certificacao_individual"] = {
            "certificado": cert or "sem_certificado", "rotas": rotas_l, "certificado_por": quem or ["nenhuma"],
            "certificada": bool(quem),
            "regra": "qualquer rota interna com evidência do kernel (axiomas padrão, fonte e fecho inalterados) certifica a "
                     "linha sozinha; prova externa não certifica"}

    residual = sorted({i for l in linhas.values() for i in l["residual"]})
    abertas_math = sorted(i for i in residual if obrigacoes[i]["estado"] == "OPEN_MATH")
    condicoes = {
        "complete": {"estado": "WITNESS_REQUIRED", "exige_provar_problema_aberto": False,
                     "motivo": "enumeração do snapshot cobre 12 repositórios públicos; privados e demais não lidos"},
        "faithful": {"estado": "PARAMETER_UNRESOLVED", "exige_provar_problema_aberto": False,
                     "motivo": "L3 (Hodge) e L5 (Yang–Mills) sem modelo genuíno na Mathlib",
                     "pendentes": [i for i in ("L3", "L5") if obrigacoes.get(i, {}).get("estado") != "VERIFIED"]},
        "provenance": {"estado": "VERIFICATION_REQUIRED", "exige_provar_problema_aberto": False,
                       "motivo": "este registro dá arquivo, commit e blob por evidência; falta testemunha Lean"},
        "empiricalValidation": {"estado": "WITNESS_REQUIRED", "exige_provar_problema_aberto": False,
                                "motivo": "via Harappan (RequiredLane.harappan): obrigação empírica separada"},
        "covered": {"estado": "WITNESS_REQUIRED", "exige_provar_problema_aberto": False,
                    "motivo": "∀ p, I.covered p: falta o índice concreto I"},
        "wellFounded_dependency": {"estado": "VERIFICATION_REQUIRED", "exige_provar_problema_aberto": False,
                                   "motivo": "a composição não encontrou ciclo, mas a boa fundação não está provada em Lean"},
        "statement": {"estado": "OPEN_MATH", "exige_provar_problema_aberto": True,
                      "motivo": "∀ p, S.statement p inclui RiemannHypothesis, Beal, NS, P≠NP, Hodge, BSD, YM",
                      "obrigacoes_abertas": abertas_math},
    }
    final_root = {
        "tipo": "MCore.GlobalVerification.V2.FINAL_ROOT S := { I : UniversalIndex S // VERIFIED_INDEX I }",
        "arquivo": fonte(os.path.join(REPO, "lean/MCore/GlobalVerification.lean")),
        "objetivo": "Nonempty (FINAL_ROOT S): construir ⟨I, v⟩",
        "estado": "OPEN_MATH", "vetor": vetor("OPEN_MATH"),
        "condicoes_VERIFIED_INDEX": condicoes,
        "C_external": "dependências fixadas por revisão (Lean v4.35.0, Mathlib 56a005855ea1); nunca prova externa de obrigação",
        "CLOSED_MATH": {"estado": "OPEN_MATH", "portao": "atk-kernel/ATK/ClosedMathGate.lean",
                        "portao_existe": os.path.exists(os.path.join(RAIZ, "ATK/ClosedMathGate.lean"))},
        "residual_R_n": residual, "obrigacoes_que_sao_os_problemas_abertos": abertas_math,
    }
    lacunas = [{"campo": c, "obrigacao": i, "estado": obrigacoes[i]["estado"] if i in obrigacoes else "OPEN_MATH",
                "fronteira_exigida": fronteira_lacuna(c)}
               for c, i in LACUNAS]
    provas_internas = [{"campo_suprido": c, "obrigacao": i, "termo_lean": t,
                        "estado": obrigacoes.get(i, {}).get("estado", "VERIFICATION_REQUIRED")}
                       for c, (i, t) in PROVAS_INTERNAS_LACUNAS.items()]
    agora = datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat()
    entradas = {k: fonte(v) for k, v in (
        ("obligations", "scripts/obligations.json"), ("terminal_gates", "scripts/terminal_gates.json"),
        ("registro_calculado", "mcnf/registro_calculado.json"), ("status_calculado", "audits/status_calculado.json"),
        ("auditoria_axiomas", "audits/auditoria_axiomas.tsv"), ("provenance", "audits/provenance.json"),
        ("classificacao_FINAL_ROOT", AUDITORIA_FR), ("elos_FINAL_ROOT", FR_JSON),
        ("composicao", os.path.abspath(a.composicao)))}
    estado = {"schema": "mcore.registro.v1", "gerado_em": agora, "gerado_por": "atk-kernel/mcnf/registro_unico.py",
              "entradas": entradas, "estados_permitidos": ESTADOS, "FINAL_ROOT": final_root, "linhas": linhas,
              "lacunas_ClosedMathReal": lacunas, "provas_internas_ClosedMathReal": provas_internas, "obrigacoes": obrigacoes,
              "CLOSED_MATH_por_teorema": fechamentos_por_teorema(tsv, prov),
              "resumo": {"linhas_fechadas_sem_prova_externa": sum(l["composicao"]["fecha_sem_prova_externa"] for l in linhas.values()),
                         "linhas": len(linhas), "obrigacoes": len(obrigacoes),
                         "por_estado": {e: sum(1 for o in obrigacoes.values() if o["estado"] == e) for e in ESTADOS},
                         "False_estabelecido_pela_composicao": comp["inconsistencia"]["False_estabelecido"]}}
    evid = {"schema": "mcore.registro.v1/evidencias", "gerado_em": agora,
            "itens": [dict(e, obrigacao=oid) for oid, o in obrigacoes.items() for e in o["evidencia_kernel"]]}
    fila = {"schema": "mcore.registro.v1/fila", "gerado_em": agora,
            "regra": "uma tarefa por obrigação não VERIFIED: atacar a premissa aberta da melhor rota (prova) e o portão "
                     "de refutação (refutação); resultado só muda estado com aceitação do kernel",
            "filas_existentes": ["atk-kernel/mcnf/equipe/pesquisa_fila.json", "atk-kernel/mcnf/director_dispatch.json"],
            "tarefas": []}
    # Divisão entre motores (DC-013): responsável, ramo, checkpoint, dependências e evidências por tarefa; motor fora de
    # DISPONIVEL libera as tarefas independentes para o próximo da ordem de substituição e mantém o checkpoint.
    handoff = json.load(open(os.path.join(SAIDA, "AGENT_HANDOFF.json"), encoding="utf-8")) \
        if os.path.exists(os.path.join(SAIDA, "AGENT_HANDOFF.json")) else {}
    motores = handoff.get("motores", {})
    lista_m = motores.get("lista", {})
    ordem = motores.get("ordem_substituicao", {"prova": ["ChatGPT", "Claude Duet"], "refutacao": ["Claude Duet", "ChatGPT"]})
    pontos = {}
    for e in handoff.get("entradas", []):
        if str(e.get("tarefa", "")).startswith("T-"):
            pontos[e["tarefa"]] = {"agente": e.get("agente", "sem_agente"), "parou_em": e.get("parou_em", "sem_data"),
                                   "proximo_passo": e.get("proximo_passo", "sem_proximo_passo"),
                                   "fonte": "registro/AGENT_HANDOFF.json#/entradas"}
    por_enunciado = {o["enunciado_lean"]: i for i, o in obrigacoes.items()}

    def atribuir(parte, independente):
        cand = ordem.get(parte, [])
        dono = cand[0] if cand else "livre"
        disp = lista_m.get(dono, {}).get("disponibilidade", "NAO_CONFIRMADO")
        if disp == "DISPONIVEL":
            return {"responsavel": dono, "disponibilidade": disp,
                    "ramo": lista_m.get(dono, {}).get("ramo_prefixo", "claude/")}
        if not independente:
            return {"responsavel": dono, "disponibilidade": disp, "ramo": lista_m.get(dono, {}).get("ramo_prefixo", "livre/"),
                    "retida_por": "depende de obrigação aberta: espera o responsável ou a dependência"}
        for alt in cand[1:]:
            if lista_m.get(alt, {}).get("disponibilidade") == "DISPONIVEL":
                return {"responsavel": alt, "disponibilidade": "DISPONIVEL", "liberada_de": dono,
                        "motivo_liberacao": f"{dono} em {disp}", "ramo": lista_m.get(alt, {}).get("ramo_prefixo", "claude/")}
        return {"responsavel": "livre", "disponibilidade": "nenhum_motor_disponivel", "liberada_de": dono, "ramo": "livre/"}

    fila["regra_motores"] = ("DC-013: prova → ChatGPT, refutação → Claude Duet, verificação → Lean (Railway), coordenação → Dot; "
                             "motor fora de DISPONIVEL em registro/AGENT_HANDOFF.json#/motores libera as tarefas independentes "
                             "para o próximo da ordem de substituição; checkpoint preservado em AGENT_HANDOFF")
    for oid, o in sorted(obrigacoes.items(), key=lambda kv: (kv[1]["estado"] != "PROOF_REQUIRED", kv[0])):
        if o["estado"] in ("VERIFIED", "CLOSED_MATH"):
            continue
        melhor = o["tentativa_prova"][0] if o["tentativa_prova"] else {}
        premissas = melhor.get("premissas_abertas", [o["enunciado_lean"]])
        deps = sorted({por_enunciado[p] for p in premissas if p in por_enunciado and por_enunciado[p] != oid
                       and obrigacoes[por_enunciado[p]]["estado"] not in ("VERIFIED", "CLOSED_MATH")})
        independente = not deps
        tid = f"T-{oid}"
        # DC-014: a rota existente conserva suas dependências; pesquisa direta é livre.
        prova_m, refut_m = atribuir("prova", independente), atribuir("refutacao", independente)
        direta_m = atribuir("prova", True)
        refut_direta_m = atribuir("refutacao", True)
        refut_direta_m["ramo"] += tid.lower() + "-refutacao-direta"
        direta_m["ramo"] = direta_m["ramo"] + tid.lower() + "-direta"
        prova_m["ramo"] = prova_m["ramo"] + tid.lower()
        refut_m["ramo"] = refut_m["ramo"] + tid.lower() + "-refutacao"
        ev_ok = [e["teorema"] for e in o["evidencia_kernel"] if e.get("resultado_kernel") == "OK"]
        fila["tarefas"].append({
            "id": f"T-{oid}", "obrigacao": oid, "linha": o["linha"], "estado_da_obrigacao": o["estado"],
            "prova": {"alvo": melhor.get("alvo", o["enunciado_lean"]),
                      "premissas_abertas": melhor.get("premissas_abertas", [o["enunciado_lean"]]),
                      "a_partir_de": {k: melhor[k] for k in ("teorema", "repo", "ramo", "arquivo", "commit") if k in melhor}},
            "refutacao": {"alvo": linhas.get(o["linha"], {}).get("portao_refutacao", {}).get("enunciado", "¬ " + o["enunciado_lean"]),
                          "candidatas": len(o["tentativa_refutacao"])},
            "certificado_exigido": o["falta_parametrizada"]["V_certificado_exigido"],
            "situacao": "PENDENTE",
            "responsavel": prova_m["responsavel"],
            "motores": {"prova": prova_m, "refutacao": refut_m, "verificacao": {"responsavel": "Lean", "via": "Railway"}},
            "dependencias": deps, "independente": independente,
            "pesquisa_alternativa": {"permitida": True, "alvo": o["enunciado_lean"],
                                     "motor": direta_m, "motor_refutacao": refut_direta_m, "dependencias_da_rota_existente": deps,
                                     "exige_prova_interna_kernel": True},
            "checkpoint": pontos.get(tid, {"estado": "sem_checkpoint", "onde_gravar": "registro/AGENT_HANDOFF.json#/entradas"}),
            "evidencias": {"kernel_ok": len(ev_ok), "teoremas": ev_ok[:10], "registro": "registro/EVIDENCE_REGISTRY.json"}})
    os.makedirs(SAIDA, exist_ok=True)
    for nome, d in (("GLOBAL_STATE.json", estado), ("EVIDENCE_REGISTRY.json", evid), ("AGENT_TASK_QUEUE.json", fila)):
        caminho = os.path.join(SAIDA, nome)
        if os.path.exists(caminho):
            d = unir(d, vetor_estrutural.remover_vetores(json.load(open(caminho, encoding="utf-8"))))
        d = vetor_estrutural.vetorizar(d, f"registro/{nome}")
        sem_nulos(d, nome)
        with open(os.path.join(SAIDA, nome), "w", encoding="utf-8") as f:
            json.dump(d, f, ensure_ascii=False, indent=1)
            f.write("\n")
    print(json.dumps(estado["resumo"], ensure_ascii=False))


CICLO = "registro compartilhado do ciclo (atk-kernel/mcnf/registro.py)"


def unir(novo, anterior):
    """Um esquema só, sem perder nada: as chaves deste gerador são reescritas; as do registro do ciclo
    (registro.py, que o Railway relê como semente: FINAL_ROOT, lacunas, auditor_kernel...) ficam como estão.
    Colisão de valor diferente guarda o valor anterior em <chave>_ciclo (ou <chave>_espelho_ATK no FINAL_ROOT);
    itens de outra origem são mantidos com `origem`; NULL do ciclo vira estado nomeado."""
    u = dict(novo)
    formato_ciclo = "schema" not in anterior
    for k, v in anterior.items():
        if k not in novo:
            u[k] = v
        elif k == "itens" and isinstance(v, list):
            meus = {json.dumps(i, sort_keys=True) for i in novo[k]}
            fora = [dict(i, origem=i.get("origem", CICLO)) for i in v
                    if isinstance(i, dict) and (formato_ciclo or i.get("origem") == CICLO)
                    and json.dumps(i, sort_keys=True) not in meus]
            u[k] = novo[k] + fora
        elif k == "FINAL_ROOT" and isinstance(v, dict) and isinstance(novo[k], dict):
            f = dict(novo[k])
            for kk, vv in v.items():
                if kk not in f:
                    f[kk] = vv
                elif f[kk] != vv and f"{kk}_espelho_ATK" not in v:
                    f[f"{kk}_espelho_ATK"] = vv
            u[k] = f
        elif v != novo[k] and f"{k}_ciclo" not in anterior:
            u[f"{k}_ciclo"] = v
    if isinstance(u.get("auditor_kernel"), dict) and u["auditor_kernel"].get("FINAL_ROOT") is None and "FINAL_ROOT" in u:
        u["auditor_kernel"]["FINAL_ROOT"] = u["FINAL_ROOT"].get("estado", "OPEN_MATH")
        u["auditor_kernel"]["FINAL_ROOT_nota"] = "o auditor grava null; aqui vale o estado calculado de FINAL_ROOT"
    if isinstance(u.get("lacunas"), list) and "lacunas_ClosedMathReal" in u:
        por_campo = {x["campo"]: x for x in u["lacunas_ClosedMathReal"]}
        for lac in u["lacunas"]:
            x = por_campo.get(lac.get("campo"))
            if x:
                lac["estado"], lac["obrigacao_registro"] = x["estado"], x["obrigacao"]
    return nomear_nulos(u)


def nomear_nulos(x):
    if x is None:
        return "PARAMETER_UNRESOLVED"
    if isinstance(x, dict):
        return {k: nomear_nulos(v) for k, v in x.items()}
    if isinstance(x, list):
        return [nomear_nulos(v) for v in x]
    return x


def sem_nulos(x, onde):
    """NULL é proibido no registro: toda ausência tem de ser um estado nomeado."""
    if x is None:
        raise SystemExit(f"valor nulo em {onde}")
    if isinstance(x, dict):
        for k, v in x.items():
            sem_nulos(v, f"{onde}.{k}")
    elif isinstance(x, list):
        for i, v in enumerate(x):
            sem_nulos(v, f"{onde}[{i}]")


if __name__ == "__main__":
    main()

