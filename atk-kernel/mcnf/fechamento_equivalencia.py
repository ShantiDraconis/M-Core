#!/usr/bin/env python3
"""Fechamento por equivalência global residual nodal, só com termos aceitos pelo kernel.

uso (da raiz do repositório): python3 -I atk-kernel/mcnf/fechamento_equivalencia.py

1. Lê todos os teoremas do núcleo (atk-kernel/ATK, HEAD) cujo módulo o kernel aceitou (COMPILADO com o mesmo
   sha256 em registro/KERNEL_DELTA.json, ou fecho auditado em audits/provenance.json) e que não alcançam prova
   externa (import Main). Nenhuma ligação vem do compositor (PR #415): só enunciados de teoremas aceitos.
2. Resolve cada nome pelo namespace e pelos `open` do arquivo, e transforma cada teorema fechado (sem parâmetro
   que não seja hipótese) em regras de Horn: (H₁ ∧ … ∧ Hₖ) → C; `A ↔ B` dá A → B e B → A.
3. Γ₀ = enunciados provados sem hipótese. Fecho positivo C(Γ₀) pelas regras (como ATK.FechamentoDual).
4. Classes de equivalência = componentes fortemente conexas das regras de uma hipótese. Uma classe só fecha se
   algum membro estiver em C(Γ₀): equivalências entre nós não provados não fecham nada (não circularidade).
5. Para cada família (obrigação do registro e raiz de Clay): FECHADA, ou o nó residual exato (a classe que falta)
   e as classes de que ela deriva. B_H = classes residuais que nenhuma outra classe residual implica; μ = |B_H|.
Saídas: registro/FECHAMENTO_EQUIVALENCIA.json e .md, sem nulos. Nenhum estado do registro muda aqui.
"""
import glob
import hashlib
import importlib.util
import json
import os
import re
import sys

RAIZ = os.getcwd()
ATK = os.path.join(RAIZ, "atk-kernel")
_s = importlib.util.spec_from_file_location("dp", os.path.join(ATK, "mcnf/dependencias_preenchidas.py"))
dp = importlib.util.module_from_spec(_s)
_s.loader.exec_module(dp)

DECL = re.compile(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([^\s:({\[]+)")
IDENT = re.compile(r"[A-Za-z_\u00C0-\u024F\u0370-\u03FF𝓝][\w.'\u00C0-\u024F\u0370-\u03FF₀-₉]*")
LOGICO = re.compile(r"[↔→∀∃=≤<≥>≠¬∧∨]|\bTendsto\b|\bNonempty\b|\bIsEmpty\b")
APELIDOS = {"𝓝": "nhds", "Tendsto": "Filter.Tendsto", "atTop": "Filter.atTop"}


def verified_recovery():
    """Opt-in declaration-scoped certificate recovery, never a blanket whitelist.

    Reuse only if toolchain, dependency manifest, audit logs, checker results
    and the complete internal import-source closure match this checkout.
    The existing source-level parser remains only a normalization layer.
    """
    if "--recovery-cert" not in sys.argv:
        return {}
    path = sys.argv[sys.argv.index("--recovery-cert") + 1]
    data = json.load(open(path, encoding="utf-8"))
    if data.get("schema") != "mcore.exact-recovery-filter.v1":
        raise ValueError("unsupported recovery certificate schema")
    def sha(rel):
        with open(os.path.join(RAIZ, rel), "rb") as f:
            return hashlib.sha256(f.read()).hexdigest()
    for key, rel in (("lean_toolchain_sha256", "atk-kernel/lean-toolchain"),
                     ("lake_manifest_sha256", "atk-kernel/lake-manifest.json")):
        if data[key] != sha(rel):
            raise ValueError("recovery toolchain/manifest mismatch: " + rel)
    for rel, digest in data["audit_files_sha256"].items():
        if sha(rel) != digest:
            raise ValueError("recovery audit file mismatch: " + rel)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    audited = {}
    checker = {}
    for rel in data["audit_files_sha256"]:
        if rel.endswith(".log"):
            body = open(os.path.join(RAIZ, rel), encoding="utf-8").read()
            for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", body):
                ax = {a.strip() for a in (match.group(2) or "").split(",") if a.strip()}
                if not ax <= allowed:
                    raise ValueError("nonstandard recovery axiom: " + match.group(1))
                audited[match.group(1)] = ax
        elif rel.endswith("RECOVERY_CHECKERS.json"):
            checker = {r["module"]: r["exit"] for r in json.load(open(os.path.join(RAIZ, rel), encoding="utf-8"))}
    valid = {}
    for mod, cert in data["modules"].items():
        rel = "atk-kernel/" + mod.replace(".", "/") + ".lean"
        closure = {"atk-kernel/" + x.replace(".", "/") + ".lean" for x in dp._fecho(mod) | {mod}}
        if cert["checker_exit"] != 0 or checker.get(mod) != 0 or sha(rel) != cert["source_sha256"]:
            continue
        if closure != set(cert["source_closure_sha256"]) or any(
            sha(p) != digest for p, digest in cert["source_closure_sha256"].items()
        ):
            continue
        valid[mod] = {n for n, ax in cert["axiom_audits"].items()
                      if n in audited and set(ax) == audited[n] and set(ax) <= allowed}
    return valid


def ler_arquivos():
    ext = dp.importa_externo()
    arqs = []
    for f in sorted(glob.glob(ATK + "/ATK/**/*.lean", recursive=True)):
        mod = os.path.relpath(f, ATK)[:-5].replace(os.sep, ".")
        if mod in ext:
            continue
        arqs.append((mod, f, open(f, encoding="utf-8").read()))
    return arqs


def contexto(src, pos):
    """Namespaces abertos e `open` em vigor na posição (aproximação por linhas antes da declaração)."""
    pilha, opens = [], set()
    for m in re.finditer(r"(?m)^(namespace|end|open|section)\b[ \t]*([^\n]*)", src[:pos]):
        k, v = m.group(1), m.group(2).strip()
        if not v:
            continue
        if k == "namespace":
            pilha.append(v.split()[0])
        elif k == "end" and pilha and v.split()[0] == pilha[-1].split(".")[-1] or (k == "end" and pilha and v.split()[0] == pilha[-1]):
            pilha.pop()
        elif k == "open" and not v.endswith(" in") and " in" not in v.split("--")[0][-4:]:
            for x in v.split("--")[0].replace("scoped", "").split():
                if x not in ("in", "Classical") and not x.startswith("("):
                    opens.add(x)
    # `open X in` logo antes da declaração
    antes = src[:pos].rstrip().splitlines()[-3:]
    for l in antes:
        mm = re.match(r"open\s+(.*)\s+in\s*$", l.strip())
        if mm:
            opens.update(mm.group(1).split())
    ns = []
    for i in range(len(pilha)):
        ns.append(".".join(pilha[: i + 1]))
    return ns[::-1], opens


def grupos(h):
    """Binders de topo `(x y : T)`, `{x : T}`, `[C]`, `⦃x : T⦄` com profundidade; None se sobrar texto solto."""
    out, d, ini, abre = [], 0, -1, ""
    pares = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
    i = 0
    while i < len(h):
        ch = h[i]
        if d == 0:
            if ch in pares:
                d, ini, abre = 1, i, ch
            elif not ch.isspace():
                return None
        else:
            if ch in "({[⦃⟨":
                d += 1
            elif ch in ")}]⦄⟩":
                d -= 1
                if d == 0:
                    corpo = h[ini + 1:i]
                    dd, k = 0, -1
                    for j, c in enumerate(corpo):
                        if c in "({[⦃⟨":
                            dd += 1
                        elif c in ")}]⦄⟩":
                            dd -= 1
                        elif c == ":" and dd == 0 and corpo[j + 1:j + 2] != "=":
                            k = j
                            break
                    if k < 0:
                        out.append(("[" if abre == "[" else abre, "", corpo.strip()))
                    else:
                        out.append(("(" if abre == "(" else abre, corpo[:k].strip(), corpo[k + 1:].strip()))
        i += 1
    return out if d == 0 else None


def has_ambient_binders(src, pos):
    """Conservative opt-in guard for unelaborated section/namespace variables.

    A theorem's written signature omits implicit section parameters. In
    particular an included variable may be retained even if its name is
    absent from the conclusion. Keep the source declaration out of the
    textual graph until a native type/term is audited. This scanner may
    over-quarantine, but must not manufacture a premise-free theorem.
    """
    stack = [("", False)]
    for m in re.finditer(r"(?m)^[ \t]*(namespace|section|end|variable|variables|include)\b[^\n]*", src[:pos]):
        command = m.group(1)
        rest = m.group(0).strip()[len(command):].strip().split("--", 1)[0].strip()
        name = rest.split()[0] if rest else ""
        if command in ("namespace", "section"):
            stack.append((name, False))
        elif command == "end":
            if len(stack) > 1:
                # Unknown or mismatched named end: fail closed rather than
                # accidentally discharge an active variable.
                if not name or name in (stack[-1][0], stack[-1][0].split(".")[-1]):
                    stack.pop()
        else:
            stack[-1] = (stack[-1][0], True)
    return any(active for _, active in stack)


def outer_horn_split(text):
    """Conservative syntactic cut for a *single* apparent outer connective.

    Do not split a quantified expression, a lambda, or a scope-sensitive term
    at its inner arrows. Do not guess associativity/precedence of multiple
    outer arrows/equivalences: preserve the complete formula as an opaque
    atom and require separate typed replay to obtain its implications.

    This is not an elaborator. A successful text cut is only a candidate
    logical edge, never a proof of the Lean type of either side.
    """
    depth = 0
    operators = []
    top_level = []
    for i, c in enumerate(text):
        if c in "([{⟨⦃":
            if depth == 0:
                top_level.append(" ")
            depth += 1
        elif c in ")]}⟩⦄":
            depth -= 1
            if depth < 0:
                return None
            if depth == 0:
                top_level.append(" ")
        elif depth == 0:
            top_level.append(c)
            if c in "→↔":
                operators.append((i, c))
    if depth != 0 or len(operators) != 1:
        return None
    scope = "".join(top_level)
    if re.search(r"[∀∃λ]|\b(?:fun|let|if|match|by)\b", scope):
        return None
    i, op = operators[0]
    a, b = text[:i].strip(), text[i + 1:].strip()
    return (op, a, b) if a and b else None


def main():
    arqs = ler_arquivos()
    recovery = verified_recovery()
    nomes, props = set(), set()
    for mod, f, src in arqs:
        for m in DECL.finditer(src):
            ns, _ = contexto(src, m.start())
            full = (ns[0] + "." if ns else "") + m.group(2)
            nomes.add(full)
            cab = src[m.end():m.end() + 300].split(":=")[0]
            if m.group(1) in ("def", "abbrev") and re.search(r":\s*Prop\s*$", cab.strip()):
                props.add(full)

    def resolve(tok, ns, opens):
        if tok in APELIDOS:
            return APELIDOS[tok]
        for p in ns + sorted(opens) + [""]:
            c = (p + "." if p else "") + tok
            if c in nomes:
                return c
        return tok

    def norm(txt, ns, opens, locais):
        out, i = [], 0
        for m in IDENT.finditer(txt):
            t = m.group(0)
            out.append(txt[i:m.start()])
            out.append(t if t in locais else resolve(t, ns, opens))
            i = m.end()
        out.append(txt[i:])
        return " ".join("".join(out).split())

    regras, provados, origem = [], {}, {}
    pulados = 0
    for mod, f, src in arqs:
        k = dp.kernel(mod)
        native = k in ("COMPILADO", "ACEITO_NO_FECHO_AUDITADO")
        if not native and mod not in recovery:
            continue
        for m in re.finditer(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:private |protected )*(theorem|lemma)\s+(\S+)([\s\S]*?):=", src):
            if "--guard-context" in sys.argv and has_ambient_binders(src, m.start()):
                pulados += 1
                continue
            sig = m.group(3)
            cut = dp.corta(sig)
            if cut < 0:
                continue
            ns, opens = contexto(src, m.start())
            hipstr, concl = sig[:cut], sig[cut + 1:]
            binders, parametrico = grupos(hipstr), False
            if binders is None:
                pulados += 1
                continue
            hips = []
            for br, nm, ty in binders:
                cabeca = resolve(re.split(r"[\s(]", ty.strip())[0], ns, opens)
                if br == "(" and (cabeca in props or LOGICO.search(ty)):
                    hips.append(norm(ty, ns, opens, set()))
                else:
                    parametrico = True
            if parametrico or re.search(r"∀|∃|fun\s|λ", concl.split("↔")[0][:0]):
                pulados += 1
                continue
            nome = (ns[0] + "." if ns else "") + m.group(2)
            if not native and nome not in recovery[mod]:
                continue
            ref = f"{os.path.relpath(f, RAIZ)}:{src[:m.start()].count(chr(10)) + 1} {nome}"
            c = norm(concl, ns, opens, set())
            # Opt-in candidate extraction; default legacy mode is untouched
            # so old/new checkpoints remain directly reproducible.
            if "--guard-outer" in sys.argv:
                c = c.strip()
                cut_outer = outer_horn_split(c)
                if cut_outer is not None:
                    op, a, b = cut_outer
                    if op == "↔":
                        regras.append((tuple(hips), a, b, ref))
                        regras.append((tuple(hips), b, a, ref))
                    else:
                        regras.append((tuple(hips), a, b, ref))
                elif hips:
                    regras.append((tuple(hips), "", c, ref))
                else:
                    provados.setdefault(c, ref)
                continue
            alvo = dp.alvo(c)
            partes = c.split(" ↔ ")
            if len(partes) == 2 and "↔" not in partes[0] and "↔" not in partes[1] and "(" not in c[:1]:
                a, b = partes
                regras.append((tuple(hips), a.strip(), b.strip(), ref))
                regras.append((tuple(hips), b.strip(), a.strip(), ref))
            elif alvo != c.strip() and "↔" not in c:
                ant = c[: len(c) - len(alvo)].rstrip().rstrip("→").strip()
                regras.append((tuple(hips + [ant]), alvo, alvo, ref) if False else (tuple(hips + [ant]), "", alvo, ref))
            elif "↔" not in c:
                if hips:
                    regras.append((tuple(hips), "", c.strip(), ref))
                else:
                    provados.setdefault(c.strip(), ref)

    # fecho positivo (Horn)
    fecho = dict(provados)
    mudou = True
    while mudou:
        mudou = False
        for hs, a, b, ref in regras:
            prem = list(hs) + ([a] if a else [])
            if b not in fecho and all(p in fecho for p in prem):
                fecho[b] = ref
                mudou = True

    # classes: SCC nas regras de uma premissa (equivalências e implicações simples)
    adj = {}
    for hs, a, b, ref in regras:
        prem = list(hs) + ([a] if a else [])
        if len(prem) == 1:
            adj.setdefault(prem[0], set()).add(b)
            adj.setdefault(b, set())
    idx, low, pilha, na, comp, cont = {}, {}, [], set(), {}, [0]
    sys.setrecursionlimit(100000)

    def tarjan(v):
        idx[v] = low[v] = cont[0]
        cont[0] += 1
        pilha.append(v)
        na.add(v)
        for w in adj.get(v, ()):
            if w not in idx:
                tarjan(w)
                low[v] = min(low[v], low[w])
            elif w in na:
                low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            c = []
            while True:
                w = pilha.pop()
                na.discard(w)
                comp[w] = v
                c.append(w)
                if w == v:
                    break
    for v in list(adj):
        if v not in idx:
            tarjan(v)
    membros = {}
    for v, r in comp.items():
        membros.setdefault(r, []).append(v)
    rev = {}
    for v, ws in adj.items():
        for w in ws:
            rev.setdefault(w, set()).add(v)

    def ancestrais(v):
        vis, st = set(), [v]
        while st:
            x = st.pop()
            for y in rev.get(x, ()):
                if y not in vis:
                    vis.add(y)
                    st.append(y)
        return vis

    gs = json.load(open(os.path.join(RAIZ, "registro/GLOBAL_STATE.json"), encoding="utf-8"))
    rotas = {r["id"]: r for r in json.load(open(os.path.join(RAIZ, "registro/ROTAS_ORACULO.json"), encoding="utf-8"))["rotas"]}
    src_rotas = open(os.path.join(ATK, "ATK/RotasOraculo.lean"), encoding="utf-8").read()
    alvos_rota = {}
    for m in re.finditer(r"theorem rota_(\w+)([\s\S]*?):=", src_rotas):
        sig = m.group(2)
        cut = dp.corta(sig)
        alvos_rota[m.group(1)] = " ".join(sig[cut + 1:].split())
    familias = []
    raizes = {"RH": "RiemannHypothesis", "Beal": "ATK.Conditional.Beal.BealConjecture", "PNP": "ATK.LigacaoPNP.PneNP",
              "BSD": "ATK.LigacaoBSD.ClayBSD", "FLT": "FermatLastTheorem"}
    alvos = [(oid, "obrigação", v["estado"], [alvos_rota.get(oid, ""), v.get("enunciado_lean", "")])
             for oid, v in gs["obrigacoes"].items()]
    alvos += [(k, "raiz", "raiz de Clay", [v]) for k, v in raizes.items()]
    classes_res = {}
    for oid, tipo, estado, chaves in alvos:
        chaves = [c for c in chaves if c]
        no = next((c for c in chaves if c in fecho), None)
        if no:
            familias.append({"id": oid, "tipo": tipo, "estado_registro": estado, "situacao": "FECHADA_NO_GRAFO",
                             "no": no, "testemunha": fecho[no], "classe": [no], "deriva_de": []})
            continue
        if estado in ("VERIFIED", "CLOSED_MATH"):
            familias.append({"id": oid, "tipo": tipo, "estado_registro": estado, "situacao": "FECHADA_NO_REGISTRO",
                             "no": chaves[0] if chaves else "sem enunciado",
                             "testemunha": "evidência do kernel no registro (objeto ou modelo, fora do grafo proposicional)",
                             "classe": [], "deriva_de": []})
            continue
        no = next((c for c in chaves if c in comp), chaves[0] if chaves else "sem enunciado")
        if no in comp:
            cls = sorted(membros[comp[no]])
            anc = ancestrais(no) - set(cls)
            anc_cls = sorted({comp[a] for a in anc if a in comp and comp[a] != comp[no]})
            classes_res[comp[no]] = cls
            sit = "RESIDUAL"
        else:
            cls, anc_cls, sit = [no], [], "RESIDUAL_ISOLADO"
        familias.append({"id": oid, "tipo": tipo, "estado_registro": estado, "situacao": sit, "no": no,
                         "testemunha": "nenhuma: nenhum membro da classe está provado sem hipótese",
                         "classe": cls[:25], "tamanho_classe": len(cls),
                         "deriva_de": [sorted(membros[c])[0] for c in anc_cls][:15]})
    # B_H: classes residuais das famílias que nenhuma outra classe residual implica
    reps = {f["id"]: comp.get(f["no"], f["no"]) for f in familias if f["situacao"].startswith("RESIDUAL")}
    bh, vistos_cls = [], set()
    for oid, r in reps.items():
        if r in vistos_cls:
            continue
        outros = {comp.get(familias_i["no"], familias_i["no"]) for familias_i in familias
                  if familias_i["situacao"].startswith("RESIDUAL") and familias_i["id"] != oid}
        f = next(x for x in familias if x["id"] == oid)
        anc = ancestrais(f["no"]) if f["no"] in adj else set()
        if not any(comp.get(a) in outros and comp.get(a) != r for a in anc):
            mesma = sorted(x for x, y in reps.items() if y == r)
            bh.append("/".join(mesma))
            vistos_cls.add(r)
    out = {"schema": "mcore.registro.v1/fechamento-equivalencia",
           "regra": "fecha só a classe que tem membro provado sem hipótese por termo aceito pelo kernel; equivalência entre nós abertos não fecha (não circularidade); nenhuma ligação do compositor",
           "grafo": {"regras": len(regras), "nos": len(adj), "provados_sem_hipotese": len(provados), "fecho_positivo": len(fecho),
                     "classes": len(membros), "classes_com_mais_de_um_no": sum(1 for v in membros.values() if len(v) > 1),
                     "teoremas_parametricos_fora": pulados},
           "B_H": sorted(bh), "mu": len(bh), "familias": familias}
    if "--export-horn" in sys.argv:
        # Candidate graph from the legacy source-level parser. The export
        # is not a proof of the parsed types or of their inhabitation.
        i = sys.argv.index("--export-horn")
        payload = {
            "scope": ("guarded source-level candidate Horn extraction; requires typed replay for mathematical acceptance"
                      if "--guard-outer" in sys.argv else
                      "legacy source-level Horn extraction; requires typed replay for mathematical acceptance"),
            "stats": out["grafo"], "unary_basis": out["B_H"],
            "facts": provados,
            "rules": [{"premises": list(hs) + ([a] if a else []),
                       "conclusion": b, "reference": ref}
                      for hs, a, b, ref in regras],
            "families": familias,
        }
        with open(sys.argv[i + 1], "w", encoding="utf-8") as f:
            json.dump(payload, f, ensure_ascii=False, indent=1)
        print(json.dumps(out["grafo"], ensure_ascii=False), "B_H", sorted(bh))
        return

    json.dump(out, open(os.path.join(RAIZ, "registro/FECHAMENTO_EQUIVALENCIA.json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    md = ["# Fechamento por equivalência global residual nodal", "",
          f"Gerado por `atk-kernel/mcnf/fechamento_equivalencia.py`. Grafo: {len(regras)} regras de teoremas aceitos pelo kernel, "
          f"{len(adj)} nós, {len(membros)} classes; {len(provados)} enunciados provados sem hipótese, fecho positivo com {len(fecho)}. "
          f"Resíduo essencial B_H = {{{', '.join(sorted(bh))}}}, μ = {len(bh)}. Nenhum estado mudou.", "",
          "| Família | Tipo | Situação | Nó | Tamanho da classe | Deriva de |", "|---|---|---|---|---|---|"]
    for f in familias:
        md.append(f"| {f['id']} | {f['tipo']} | {f['situacao']} | `{f['no'][:90]}` | {f.get('tamanho_classe', 1)} | "
                  f"{'; '.join('`' + d[:60] + '`' for d in f['deriva_de'][:3]) or '—'} |")
    open(os.path.join(RAIZ, "registro/FECHAMENTO_EQUIVALENCIA.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")
    print(json.dumps(out["grafo"], ensure_ascii=False), "B_H", sorted(bh))
    for f in familias:
        print(f["id"], f["situacao"], f.get("tamanho_classe", 1), f["no"][:80])


if __name__ == "__main__":
    main()
