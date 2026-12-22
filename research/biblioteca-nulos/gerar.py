#!/usr/bin/env python3
"""Gera a biblioteca de nulos. Uso: python3 gerar.py <destino> [raiz-do-repo-M-Core]
Edite os dados abaixo e rode de novo; não edite as fichas à mão."""
import json, math, os, re, sqlite3, subprocess, sys, tempfile, shutil, collections

OUT = sys.argv[1]; REPO = sys.argv[2] if len(sys.argv) > 2 else None
HERE = os.path.dirname(os.path.abspath(__file__))
FAM = json.load(open(os.path.join(HERE, "familias.json"), encoding="utf-8"))

# ---------------- tipos específicos: slug -> dados ----------------
T = {}
def t(slug, nome, grupo, definicao, comportamento, evidencia, falta="—", rel=(), lean=None):
    T[slug] = dict(nome=nome, grupo=grupo, definicao=definicao, comportamento=comportamento,
                   evidencia=evidencia, falta=falta, rel=list(rel), lean=lean)
LEAN = "teorema em `Lib.lean`, **não compilado**"
PADRAO = "definição padrão (Mathlib); sem teste aqui"

# A. zeros por modo de aproximação (filtros)
G1 = "A. Zeros por modo de aproximação"
t("zero-exato", "NULL^0 (zero exato)", G1, "filtro principal `pure 0`: a quantidade é igual a 0.",
  ["`f =ᶠ[l] 0`: nula, não apenas pequena", "`pure 0 ≤ 𝓝 0`"], LEAN, rel=["null-vizinhanca"], lean="exato_le")
t("null-vizinhanca", "NULL (tende a zero)", G1, "`Tendsto f l (𝓝 0)`.",
  ["soma e produto de dois ficam em `NULL`", "não implica `f = 0`"], PADRAO,
  rel=["zero-exato", "null-mais", "null-menos"], lean="exato_le")
t("null-mais", "NULL^+", G1, "`𝓝[>] (0:ℝ)`: aproximação por valores positivos.",
  ["`1/x → +∞`", "disjunto de `NULL^-`", "soma de dois continua em `NULL^+`", "produto `NULL^+ · NULL^-` cai em `NULL^-`"],
  "só a disjunção está em `Lib.lean` (**não compilado**); demais itens: fatos padrão sem teste aqui",
  rel=["null-menos", "null-furado", "polo"], lean="mais_menos_disjuntos")
t("null-menos", "NULL^-", G1, "`𝓝[<] (0:ℝ)`: aproximação por valores negativos.",
  ["`1/x → −∞`", "produto de dois cai em `NULL^+`"], "só a disjunção está em `Lib.lean` (**não compilado**); demais itens: fatos padrão sem teste aqui", rel=["null-mais", "null-furado"], lean="mais_menos_disjuntos")
t("null-furado", "NULL^± (nunca zero)", G1, "`𝓝[≠] (0:ℝ)`: tende a zero sem atingi-lo.",
  ["`NULL^± = NULL^- ⊔ NULL^+`", "é o domínio das formas indeterminadas"], LEAN,
  rel=["null-mais", "null-menos", "ind-0-sobre-0"], lean="furado_eq")
t("null-complexo", "NULL^ℂ", G1, "`𝓝[≠] (0:ℂ)`.", ["infinitas direções `r·e^{iθ}`, `r → 0⁺`"], PADRAO, rel=["null-raio"])
t("null-raio", "NULL^θ (direção fixa)", G1, "imagem de `NULL^+` por `r ↦ r·e^{iθ}`.",
  ["uma classe para cada θ ∈ [0, 2π)"], PADRAO, rel=["null-complexo", "null-mais"])
t("null-oscilatorio", "NULL^osc", G1, "sequência como `(−1)ⁿ/n`: tende a 0 trocando de sinal.",
  ["não fica eventualmente em `NULL^+` nem em `NULL^-`"], PADRAO, rel=["null-furado"])
t("null-infinitesimal", "NULL^ε", G1, "`Hyperreal.epsilon`: positivo e menor que todo real positivo.",
  ["é um número, em ℝ* e não em ℝ", "`ε · ω = 1`"], PADRAO, rel=["null-mais"])
t("null-taxa-log", "NULL^{1/log}", G1, "`O(1/log N)`.", ["mais lento que qualquer potência `N^{-α}`",
  "é a taxa pedida por O1, mais forte que RH"], PADRAO, rel=["sorry-O1m", "null-taxa-potencia"])
t("null-taxa-potencia", "NULL^{α}", G1, "`O(N^{-α})`, `α > 0`.", ["`N^{-α}·N^{-β} = N^{-(α+β)}`"], PADRAO,
  rel=["null-taxa-log", "null-taxa-exp"])
t("null-taxa-exp", "NULL^{exp}", G1, "`O(e^{-cN})`, `c > 0`.", ["mais rápido que qualquer potência"], PADRAO,
  rel=["null-taxa-potencia"])

# B. formas indeterminadas
G2 = "B. Indeterminações e polos"
def ind(slug, nome, forma, testemunhas, rel=(), lean=None, ev=None):
    t(slug, nome, G2, f"forma-limite `{forma}`: os limites das partes não determinam o limite do todo.",
      testemunhas, ev or (LEAN if lean else "exemplos analíticos padrão; sem teste aqui"), rel=rel, lean=lean)
ind("ind-0-sobre-0", "I^{0/0}", "0/0", ["`(L·x)/x → L` para **todo** L real: não há um valor único"],
    rel=["null-furado", "lean-div-zero"], lean="zero_sobre_zero_realiza_todo_L")
ind("ind-inf-sobre-inf", "I^{∞/∞}", "∞/∞", ["`(L·n)/n → L`", "`n²/n → ∞`"], rel=["ind-0-sobre-0"])
ind("ind-0-vezes-inf", "I^{0·∞}", "0·∞", ["`(L/n)·n → L`", "`(1/n)·n² → ∞`"], rel=["ind-0-sobre-0"])
ind("ind-inf-menos-inf", "I^{∞−∞}", "∞−∞", ["`(n+L) − n → L`", "`n² − n → ∞`"])
ind("ind-0-elev-0", "I^{0^0}", "0⁰", ["`x^x → 1` em `NULL^+`", "`(e^{-1/x})^x → e^{-1}`"], rel=["null-mais"])
ind("ind-1-elev-inf", "I^{1^∞}", "1^∞", ["`(1+L/n)^n → e^L`"])
ind("ind-inf-elev-0", "I^{∞^0}", "∞⁰", ["`n^{1/n} → 1`", "`(e^n)^{1/n} → e`"])
t("polo", "I^{polo}", G2, "`a/x`, `a ≠ 0`, `x → 0`.", ["não é indeterminação: o módulo vai a ∞", "o sinal depende do lado"], PADRAO,
  rel=["null-mais", "null-menos"])

# C. valores-lixo do Lean/Mathlib
G3 = "C. Zeros por convenção no Lean (valores-lixo)"
def junk(slug, nome, expr, lean, protecao, rel=()):
    t(slug, nome, G3, f"`{expr} = 0` por convenção, porque as funções em Lean são totais.",
      ["o resultado é um zero exato indistinguível do zero legítimo", "proteção: " + protecao], LEAN, rel=["zero-exato", *rel], lean=lean)
junk("lean-div-zero", "0^{div}", "(a : ℝ) / 0", "lixo_div", "hipótese `b ≠ 0`", ["ind-0-sobre-0", "polo"])
junk("lean-log-zero", "0^{log}", "Real.log 0", "lixo_log", "hipótese de positividade")
junk("lean-raiz-negativa", "0^{√}", "Real.sqrt (-1)", "lixo_sqrt", "hipótese `0 ≤ x`")
junk("lean-sinf-vazio", "0^{sInf}", "sInf (∅ : Set ℝ)", "lixo_sinf", "provar conjunto não vazio e limitado")
junk("lean-nat-sub", "0^{ℕ−}", "(2 : ℕ) - 3", "lixo_natsub", "hipótese `b ≤ a` ou usar ℤ")
junk("lean-integral", "0^{∫}", "∫ f (f não integrável)", "lixo_integral", "provar `Integrable f`")

# D. estados computacionais (calculados por execução)
G4 = "D. Nulos computacionais (executados)"
def run(cmd, code, suf):
    d = tempfile.mkdtemp(); p = os.path.join(d, "p" + suf); open(p, "w").write(code)
    if suf == ".c":
        subprocess.run(["gcc", p, "-o", p + ".x", "-lm"], check=True); r = subprocess.run([p + ".x"], capture_output=True, text=True, check=True)
    else:
        r = subprocess.run(cmd + [p], capture_output=True, text=True, check=True)
    shutil.rmtree(d); return r.stdout
COLS = ["x == x", "x + 1 absorve", "x * 0 absorve", "x é falso"]
MEAS = {}
def pyprobe(x):
    def op(f):
        try: r = f()
        except TypeError: return "erro"
        return "sim" if (r is x or (isinstance(r, float) and isinstance(x, float) and math.isnan(r) and math.isnan(x))) else "não"
    return ["sim" if x == x else "não", op(lambda: x + 1), op(lambda: x * 0), "sim" if not x else "não"]
MEAS["py-none"] = pyprobe(None); MEAS["py-nan"] = pyprobe(float("nan"))
db = sqlite3.connect(":memory:"); q = lambda e: db.execute("select " + e).fetchone()[0]
nz = lambda v: "indefinido" if v is None else ("sim" if v else "não")
MEAS["sql-null"] = [nz(q("NULL = NULL")), "sim" if q("NULL + 1") is None else "não", "sim" if q("NULL * 0") is None else "não",
                    "indefinido" if q("NOT NULL") is None else "não"]
js = """const f=x=>{const s=v=>Object.is(v,x)?'sim':'não';return [x===x?'sim':'não',s(x+1),s(x*0),x?'não':'sim']};
console.log(JSON.stringify({'js-null':f(null),'js-undefined':f(undefined),'js-nan':f(NaN)}))"""
MEAS.update(json.loads(run(["node"], js, ".js")))
c = r"""#include <stdio.h>
#include <math.h>
#include <stddef.h>
int main(void){volatile double z=0;double n=z/z;void*volatile p=NULL;
printf("%d %d %d %d %d %d\n",n==n,!!isnan(n+1),!!isnan(n*0),!n,p==p,!p);}"""
v = ["sim" if int(a) else "não" for a in run([], c, ".c").split()]
MEAS["c-nan"] = v[:4]; MEAS["c-null"] = [v[4], "n/a", "n/a", v[5]]
nomes = {"py-none": "None (Python)", "py-nan": "NaN (Python)", "sql-null": "NULL (SQL)", "js-null": "null (JS)",
         "js-undefined": "undefined (JS)", "js-nan": "NaN (JS)", "c-nan": "NaN (C)", "c-null": "NULL (C)"}
for s, n in nomes.items():
    t(s, n, G4, f"o valor `{n}` do ambiente de execução.", [f"{col}: **{val}**" for col, val in zip(COLS, MEAS[s])],
      "executado pelo gerador", rel=["desconhecido"] if s == "sql-null" else [])
sinais = run(["node"], "console.log([Object.is(0,-0), 0===-0, 1/0, 1/-0, 5e-324/2].join(' '))", ".js").split()
t("zero-ieee-mais", "+0.0", G4, "zero IEEE 754 com sinal positivo.", [f"`1/+0.0 = {sinais[2]}`", f"`+0 === -0`: {sinais[1]}, `Object.is(+0,-0)`: {sinais[0]}"],
  "executado pelo gerador", rel=["zero-ieee-menos"])
t("zero-ieee-menos", "-0.0", G4, "zero IEEE 754 com sinal negativo.", [f"`1/-0.0 = {sinais[3]}`"], "executado pelo gerador", rel=["zero-ieee-mais"])
t("subfluxo", "0^{underflow}", G4, "resultado não nulo arredondado para zero.", [f"`5e-324/2 = {sinais[4]}`"], "executado pelo gerador", rel=["zero-exato"])
t("desconhecido", "Unknown (Kleene)", G4, "terceiro valor lógico; F=0, I=½, V=1.", ["`p∧q = min`, `p∨q = max`, `¬p = 1−p`"],
  "coincide com o SQL executado; ver `MCNF.lean`", rel=["sql-null"])
t("nao-terminacao", "⊥ (não terminação)", G4, "`Part.none`: computação sem valor.", ["`Part.bind` de `none` é `none`", "não é decidível em geral"], PADRAO)

# E. obrigações (sorry^X)
G5 = "E. Obrigações de prova (sorry^X)"
def ob(i, alvo, falta, rel=(), estado="ABERTA", nome=None):
    t(f"sorry-{i}", nome or f"sorry^{i}", G5, f"obrigação: {alvo}",
      ["um `sorry` aqui introduz `sorryAx`; o auditor rejeita a linha", "estado: **" + estado + "**"],
      "registrada em `atk-kernel/scripts/obligations.json`", falta, rel)
ob("O1m", "`Tendsto DN atTop (𝓝 0)` (equivale a RH).", "prova, ou compilar e integrar uma prova externa", ["null-vizinhanca", "null-taxa-log"])
ob("O2", "`ExclusaoResidualDescida` (equivale a Beal).", "toda a parte residual", [])
ob("O3", "cota a priori da enstrofia.", "um controle que não siga só da desigualdade de energia", [])
ob("O4", "`SAT ∉ P`.", "cota superpolinomial para uma família explícita", [])
ob("O5", "classes de Hodge algébricas em codimensão média.", "a algebricidade", ["sorry-L3", "sorry-B5"])
ob("O6", "posto = posto analítico quando ≥ 2.", "qualquer caso geral", ["sorry-O7", "sorry-L4"])
ob("O7", "fórmula refinada de BSD.", "finitude de Ш em geral", ["sorry-O6", "sorry-L4"])
ob("O8", "construção 4D com axiomas OS e clustering `m > 0`.", "limite contínuo com `m` uniforme", ["sorry-L5", "sorry-B7"])
ob("L3", "modelo genuíno de Hodge.", "cohomologia, decomposição e classe de ciclo", ["sorry-O5"], "ABERTA (ausente na Mathlib)")
ob("L4", "modelo genuíno de BSD.", "modelo completo (depende de Modularidade)", ["sorry-O6"], "PARCIAL")
ob("L5", "modelo genuíno de Yang–Mills.", "campos de calibre e `IsQuantumYM`", ["sorry-O8"], "ABERTA (ausente na Mathlib)")
for i, alvo in [("B2", "`FermatLastTheorem` (só necessária na rota com pontes)."), ("B5", "casos conhecidos de Hodge."),
                ("B6", "Gross–Zagier–Kolyvagin."), ("B7", "reconstrução de Osterwalder–Schrader."), ("B8", "Darmon–Merel.")]:
    ob(i, alvo, "formalização de teorema publicado", [], "PARCIAL" if i == "B2" else "PUBLICADA, NÃO FORMALIZADA")
t("sorry-tail", "sorry^tail", G5, "estimativa de cauda da soma de Báez-Duarte.",
  ["**não é uma obrigação aberta**: a cauda tem identidade no código",
   "`ATK.BaezDuarteBridge.integral_tail_weighted`: `∫_{t>1} t^{σ−1}·|res c t| = |tailS c| / (1−σ)` para `σ < 1`"],
  "teorema presente no `main` (`atk-kernel/ATK/BaezDuarteBridge.lean`); não recompilado aqui",
  "se você quer outra cauda, é preciso enunciá-la", ["sorry-O1m"])

# relações simétricas
for s, d in T.items():
    for r in d["rel"]:
        assert r in T, (s, r)
for s, d in list(T.items()):
    for r in d["rel"]:
        if s not in T[r]["rel"]: T[r]["rel"].append(s)

# ---------------- 80 famílias ----------------
CAT = {"M": "conceito matemático com definição padrão", "C": "estado computacional",
       "L": "estado lógico ou de prova", "F": "conceito de física ou dinâmica (exige fixar o modelo)",
       "D": "estado de dados ou informação"}
cls = {}
for k, ids in {"C": "02 03 11 13 17 41 42 43 44 45 46 47 48 50", "L": "05 06 07 19 20 21 22 23 24 25 26 27 28 29 30 32 33 34",
               "F": "68 69 70 71 72 73 74 75 76 77 78", "D": "01 12 16 49 51 52 53 54"}.items():
    for i in ids.split(): cls[i] = k
link = {"01": ["sql-null", "c-null", "js-null"], "02": ["py-none"], "03": ["py-nan", "js-nan", "c-nan"], "04": ["js-undefined"],
        "05": ["sorry-O1m", "sorry-tail"], "08": ["zero-exato", "null-vizinhanca", "null-mais", "null-menos", "zero-ieee-mais", "lean-div-zero"],
        "09": ["ind-inf-sobre-inf", "polo"], "10": ["ind-0-sobre-0", "ind-0-vezes-inf", "ind-inf-menos-inf", "ind-0-elev-0", "ind-1-elev-inf", "ind-inf-elev-0"],
        "12": ["desconhecido"], "13": ["nao-terminacao"], "14": ["polo"], "37": ["null-vizinhanca"], "38": ["null-oscilatorio"],
        "39": ["null-infinitesimal"], "42": ["subfluxo"], "60": ["null-vizinhanca"]}
fslug = {k: f"f{k}-{v[0].lower()}" for k, v in FAM.items()}

# ---------------- escrita ----------------
shutil.rmtree(os.path.join(OUT, "tipos"), ignore_errors=True); shutil.rmtree(os.path.join(OUT, "familias"), ignore_errors=True)
os.makedirs(os.path.join(OUT, "tipos")); os.makedirs(os.path.join(OUT, "familias"))
w = lambda p, s: open(os.path.join(OUT, p), "w", encoding="utf-8").write(s)
fams_of = collections.defaultdict(list)
for k, l in link.items():
    for s in l: assert s in T, s; fams_of[s].append(k)
for s, d in T.items():
    md = f"# {d['nome']}\n\n[Índice](../README.md) · grupo: {d['grupo']}\n\n## Definição\n\n{d['definicao']}\n\n## Comportamento\n\n"
    md += "".join(f"- {c}\n" for c in d["comportamento"])
    md += f"\n## Evidência\n\n{d['evidencia']}" + (f" (`{d['lean']}`)" if d["lean"] else "") + f"\n\n## O que falta\n\n{d['falta']}\n\n## Ligações\n\n"
    md += "".join(f"- [{T[r]['nome']}]({r}.md)\n" for r in d["rel"])
    md += "".join(f"- família [{k} {FAM[k][0]}](../familias/{fslug[k]}.md)\n" for k in fams_of[s])
    if not d["rel"] and not fams_of[s]: md += "- nenhuma registrada\n"
    w(f"tipos/{s}.md", md)
for k, (n, desc) in sorted(FAM.items()):
    cat = cls.get(k, "M")
    md = f"# Família {k}: {n}\n\n[Índice](../README.md)\n\n- Natureza: {desc}\n- Classe: {CAT[cat]}\n\n## Tipos específicos\n\n"
    md += "".join(f"- [{T[s]['nome']}](../tipos/{s}.md)\n" for s in link.get(k, [])) or "Nenhum ainda: a família é só um rótulo até alguém fixar domínio, operações e leis.\n"
    w(f"familias/{fslug[k]}.md", md)

# ---------------- frequências ----------------
freq = ["## Frequência dos comportamentos executados", "",
        f"Base: {len(MEAS)} nulos computacionais. Conta quantos respondem **sim**.", "", "| Comportamento | sim | de |", "|---|---|---|"]
rows = [(col, sum(v[i] == "sim" for v in MEAS.values()), sum(v[i] != "n/a" for v in MEAS.values())) for i, col in enumerate(COLS)]
freq += [f"| {c_} | {a} | {b} |" for c_, a, b in sorted(rows, key=lambda r: -r[1] / r[2])]
if REPO:
    head = subprocess.run(["git", "-C", REPO, "rev-parse", "--short", "origin/main"], capture_output=True, text=True, check=True).stdout.strip()
    files = subprocess.run(["git", "-C", REPO, "ls-tree", "-r", "--name-only", "origin/main"], capture_output=True, text=True, check=True).stdout.split("\n")
    lean = [f for f in files if f.endswith(".lean")]
    blob = subprocess.run(["git", "-C", REPO, "cat-file", "--batch"], input="".join(f"origin/main:{f}\n" for f in lean).encode(), capture_output=True, check=True).stdout
    src = []; i = 0
    while i < len(blob):
        j = blob.index(b"\n", i); n = int(blob[i:j].split()[-1]); src.append(blob[j + 1:j + 1 + n].decode("utf-8", "replace")); i = j + 1 + n + 1
    code = "\n".join(re.sub(r"--.*|\"(?:\\.|[^\"\\\n])*\"", "", re.sub(r"/-.*?-/", "", x, flags=re.S)) for x in src)
    pats = [("`Real.log` (candidato a 0^{log})", r"Real\.log\b"), ("`⨅` / `sInf` (candidato a 0^{sInf})", r"⨅|\bsInf\b"),
            ("`∫` (candidato a 0^{∫})", r"∫"), ("`Real.sqrt` / `√` (candidato a 0^{√})", r"Real\.sqrt\b|√"),
            ("`𝓝 0` (NULL)", r"𝓝 \(?0\b"), ("`𝓝[>]` (NULL^+)", r"𝓝\[>\]"), ("`𝓝[<]` (NULL^-)", r"𝓝\[<\]"), ("`𝓝[≠]` (NULL^±)", r"𝓝\[≠\]"),
            ("`=o[` / `=O[` (taxas)", r"=[oO]\["), ("`none`", r"\bnone\b"), ("`sorry`", r"\bsorry\b"), ("`admit`", r"\badmit\b"),
            ("linha `axiom`", r"(?m)^\s*axiom\s")]
    counts = sorted(((n_, len(re.findall(p, code))) for n_, p in pats), key=lambda r: -r[1])
    freq += ["", "## Frequência no código Lean do M-Core", "",
             f"{len(lean)} arquivos `.lean` do `main` (`{head}`), sem comentários nem strings. Contagem textual, do mais ao menos frequente.",
             "Inclui arquivos fora do `atk-kernel` e históricos, que o auditor não certifica.", "", "| Construção | ocorrências |", "|---|---|"]
    freq += [f"| {n_} | {c_} |" for n_, c_ in counts]
    fora = [f for f, x in zip(lean, src) if re.search(r"\bsorry\b|^\s*axiom\s", re.sub(r"--.*|\"(?:\\.|[^\"\\\n])*\"", "", re.sub(r"/-.*?-/", "", x, flags=re.S)), re.M)]
    freq += ["", "Arquivos com `sorry` ou `axiom`: " + (", ".join(f"`{f}`" for f in fora) or "nenhum") + "."]
w("FREQUENCIA.md", "# Frequência\n\n[Índice](README.md)\n\n" + "\n".join(freq) + "\n")

idx = f"""# Biblioteca de nulos, zeros e indeterminados

{len(T)} tipos específicos e {len(FAM)} famílias. Classe: **ferramenta** (matemática e comportamentos conhecidos).
Não resolve nenhuma obrigação: `FINAL_ROOT` continua `null`.

- [Frequência dos comportamentos](FREQUENCIA.md)
- [Auditoria de valores-lixo nas obrigações](AUDITORIA.md)
- [`Lib.lean`](Lib.lean) (não compilado)
- Regenerar: `python3 gerar.py . <repo>`

## Tipos
"""
for g in dict.fromkeys(d["grupo"] for d in T.values()):
    idx += f"\n### {g}\n\n| Tipo | Definição |\n|---|---|\n"
    idx += "".join(f"| [{d['nome'].replace('|', '/')}](tipos/{s}.md) | {d['definicao']} |\n" for s, d in T.items() if d["grupo"] == g)
idx += "\n## Nulos computacionais lado a lado\n\n| Valor | " + " | ".join(COLS) + " |\n|---|" + "---|" * len(COLS) + "\n"
idx += "".join(f"| [{nomes[s]}](tipos/{s}.md) | " + " | ".join(MEAS[s]) + " |\n" for s in nomes)
idx += "\n## 80 famílias\n\n| ID | Família | Natureza | Tipos ligados |\n|---|---|---|---|\n"
idx += "".join(f"| {k} | [{n}](familias/{fslug[k]}.md) | {d} | {len(link.get(k, []))} |\n" for k, (n, d) in sorted(FAM.items()))
w("README.md", idx)

# links
bad = []
for root, _, fs in os.walk(OUT):
    for f in fs:
        if f.endswith(".md"):
            for l in re.findall(r"\]\(([^)#]+)\)", open(os.path.join(root, f), encoding="utf-8").read()):
                if not l.startswith("http") and not os.path.exists(os.path.join(root, l)): bad.append((f, l))
print("tipos", len(T), "familias", len(FAM), "links quebrados", bad)
print("\n".join(freq))
