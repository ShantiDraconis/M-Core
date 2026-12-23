#!/usr/bin/env python3
"""Motor binário de preenchimento (protótipo experimental).

Implementa os oito operadores da proposta como funções concretas sobre bits:
  R  representação binária          -> bits UTF-8 + assinatura SimHash de 256 bits por declaração
  D  detecção de lacunas            -> estado s = R(enunciado) || ?^L (posição da prova desconhecida)
  I  isolamento da informação       -> as posições '?' ficam restritas ao termo de prova (P ou ¬P)
  E  emaranhamento de relações      -> distância de Hamming e sobreposição de bits entre assinaturas
  G  geração de estados candidatos  -> (molde, lema) ordenados por E; desempates e numerais vindos
                                       dos bits de π, e, φ, √2 (geradores, nunca axiomas)
  X  eliminação de incompatíveis    -> máscara binária: o símbolo de cabeça da conclusão do lema
                                       precisa aparecer na assinatura do alvo
  S  síntese                        -> texto Lean de cada candidato
  V  validação independente         -> kernel do Lean (feito por rodar_kernel.py)

A linha de base usa o mesmo orçamento com táticas genéricas (exact?, aesop, simp, ...) e
recuperação por sobreposição de nomes, sem nenhum dos operadores acima.
"""
import hashlib, json, math, re, sys, random
from collections import Counter

TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9.'!?₀-₉]*|[^\sA-Za-z_0-9]")
STOP = {"(", ")", ":", ",", "→", "∀", "∃", "fun", "=>", "↦", "{", "}", "[", "]", "Prop", "Type", "_"}


def toks(s):
    return [t for t in TOK.findall(s) if t not in STOP]


# ---------------------------------------------------------------- R
def simhash(s, nbits=256):
    ts = toks(s)
    grams = ts + [a + " " + b for a, b in zip(ts, ts[1:])] + [" ".join(ts[i:i + 3]) for i in range(len(ts) - 2)]
    acc = [0] * nbits
    for g in grams:
        h = int.from_bytes(hashlib.sha256(g.encode()).digest(), "big")
        for i in range(nbits):
            acc[i] += 1 if (h >> i) & 1 else -1
    return sum(1 << i for i in range(nbits) if acc[i] > 0)


def bitset(s, nbits=1024):
    v = 0
    for t in set(toks(s)):
        v |= 1 << (int.from_bytes(hashlib.sha256(t.encode()).digest()[:4], "big") % nbits)
    return v


def popcount(x):
    return bin(x).count("1")


# ---------------------------------------------------------------- fontes (geradores)
def constant_bits(name, nbits=4096):
    import mpmath
    mpmath.mp.prec = nbits + 64
    v = {"pi": mpmath.pi, "e": mpmath.e, "phi": (1 + mpmath.sqrt(5)) / 2, "sqrt2": mpmath.sqrt(2)}[name]
    frac = v - mpmath.floor(v)
    n = int(mpmath.floor(frac * (mpmath.mpf(2) ** nbits)))
    return [(n >> (nbits - 1 - i)) & 1 for i in range(nbits)]


class BitStream:
    def __init__(self, names=("pi", "e", "phi", "sqrt2")):
        self.bits = []
        for n in names:
            self.bits += constant_bits(n)
        self.pos = 0

    def take(self, k):
        out = 0
        for _ in range(k):
            out = (out << 1) | self.bits[self.pos % len(self.bits)]
            self.pos += 1
        return out


# ---------------------------------------------------------------- D, I
def estado(goal_stmt, slot_len=64):
    """Estado com lacunas: bits conhecidos do enunciado seguidos de '?' na posição da prova."""
    b = "".join(f"{x:08b}" for x in goal_stmt.encode())
    return {"conhecidos": len(b), "desconhecidos": slot_len, "posicao_lacuna": [len(b), len(b) + slot_len]}


# ---------------------------------------------------------------- X
def head_symbol(stmt):
    """Símbolo de cabeça da conclusão (depois da última seta de nível superior)."""
    depth, last = 0, 0
    for i, ch in enumerate(stmt):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif ch == "→" and depth == 0:
            last = i + 1
    concl = stmt[last:].strip()
    ts = [t for t in toks(concl) if re.match(r"[A-Za-z_]", t)]
    return ts[0] if ts else None


TEMPLATES_MOTOR = [
    "exact {L}", "apply {L}", "simpa using {L}", "exact ({L}).mp (by assumption)", "exact ({L}).mpr (by assumption)",
    "first | exact {L} | exact ({L} _) | exact ({L} _ _)", "unfold {G0} at *; exact {L}", "refine {L} ?_ <;> assumption",
    "intro h; exact absurd ({L}) h", "intro h; exact {L} h",
]

BASELINE_TACTICS = [
    "exact?", "aesop", "simp", "norm_num", "decide", "rfl", "trivial", "tauto", "omega", "linarith", "positivity",
    "simp_all", "constructor <;> simp", "intro h; exact?", "unfold {G0} at *; aesop", "unfold {G0} at *; simp",
]


def gerar(goal, corpus, K, stream, exclude, neg=False):
    """Operadores E, G, X, S do motor."""
    stmt = goal["t"]
    sg, bg = simhash(stmt), bitset(stmt)
    goal_toks = set(toks(stmt))
    scored = []
    for d in corpus:
        if d["n"] in exclude or d["k"] != "thm":
            continue
        ham = popcount(sg ^ d["_sh"])
        ov = popcount(bg & d["_bs"]) / max(1, popcount(bg | d["_bs"]))
        # X: máscara de compatibilidade da cabeça
        h = d.get("_head")
        compat = (h is None) or (h in goal_toks) or (h.split(".")[-1] in {t.split(".")[-1] for t in goal_toks})
        if not compat:
            continue
        scored.append((ham - 64 * ov, d["n"]))
    scored.sort()
    lemmas = [n for _, n in scored[: max(4, K)]]
    cands, seen = [], set()
    g0 = goal.get("g0", "id")
    i = 0
    while len(cands) < K and lemmas:
        # G: o molde é escolhido pelos bits das constantes; o lema segue a ordem de E com salto também ditado pelos bits
        L = lemmas[(i + stream.take(2)) % len(lemmas)]
        T = TEMPLATES_MOTOR[stream.take(4) % len(TEMPLATES_MOTOR)]
        if neg and not T.startswith("intro"):
            T = "intro h; exact absurd h (by " + T + ")" if stream.take(1) else T
        c = "by " + T.format(L=L, G0=g0)
        if c not in seen:
            seen.add(c)
            cands.append({"tac": c, "lema": L, "origem": "motor"})
        i += 1
        if i > 50 * K:
            break
    # parâmetros: testemunhas numéricas a partir dos bits (para alvos existenciais)
    if "∃" in stmt and len(cands) < K + 4:
        for _ in range(4):
            k = stream.take(8)
            cands.append({"tac": f"by exact ⟨{k}, by norm_num⟩", "lema": None, "origem": "motor-param"})
    return cands[:K]


def baseline(goal, corpus, K, exclude):
    stmt = goal["t"]
    g0 = goal.get("g0", "id")
    gt = Counter(toks(stmt))
    cands = [{"tac": "by " + t.format(G0=g0), "lema": None, "origem": "base"} for t in BASELINE_TACTICS]
    df = Counter()
    for d in corpus:
        df.update(set(d["_toks"]))
    N = len(corpus)
    sc = []
    for d in corpus:
        if d["n"] in exclude or d["k"] != "thm":
            continue
        s = sum(gt[t] * math.log(N / (1 + df[t])) for t in set(d["_toks"]) if t in gt)
        sc.append((-s, d["n"]))
    sc.sort()
    for _, L in sc:
        if len(cands) >= K:
            break
        for T in ("exact {L}", "simpa using {L}"):
            if len(cands) < K:
                cands.append({"tac": "by " + T.format(L=L), "lema": L, "origem": "base"})
    return cands[:K]


def preparar(corpus):
    for d in corpus:
        d["_sh"] = simhash(d["t"])
        d["_bs"] = bitset(d["t"])
        d["_head"] = head_symbol(d["t"])
        d["_toks"] = toks(d["t"])
    return corpus
