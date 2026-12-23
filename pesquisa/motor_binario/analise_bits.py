#!/usr/bin/env python3
"""Análise do corpus em bits nas dimensões da proposta e teste posicional:
os bits do trecho de um enunciado aberto (bloqueio) se distinguem dos bits de um teorema provado?

Medida: AUC (Mann–Whitney) de cada estatística de bits entre os dois grupos. AUC ≈ 0,5 = indistinguível.
"""
import json, os, re, sys, zlib, hashlib, math
import numpy as np

ROOT = '/home/claude/m-core/atk-kernel'
mods = json.load(open(sys.argv[1]))
alvos = set(json.load(open(sys.argv[2])))       # nomes curtos/completos dos bloqueios com enunciado
out = sys.argv[3]

blob = b""
spans = []   # (nome_completo, ini, fim, tipo)
DECL = re.compile(rb"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev)\s+([^\s:(\[{]+)", re.M)
for m in sorted(mods):
    p = os.path.join(ROOT, m.replace('.', '/') + '.lean')
    src = open(p, 'rb').read()
    base = len(blob)
    ns = re.findall(rb"^namespace\s+(\S+)", src, re.M)
    hits = list(DECL.finditer(src))
    for i, h in enumerate(hits):
        end = hits[i + 1].start() if i + 1 < len(hits) else len(src)
        short = h.group(2).decode(errors='replace')
        spans.append((short, base + h.start(), base + end, h.group(1).decode()))
    blob += src

bits = np.unpackbits(np.frombuffer(blob, dtype=np.uint8))
res = {"corpus": {"modulos": len(mods), "bytes": len(blob), "bits": int(bits.size),
                  "sha256": hashlib.sha256(blob).hexdigest(),
                  "nota": "fontes .lean do fecho de imports dos bloqueios matemáticos testados (202 módulos); o corpus de 17.104.656 bits citado na proposta não está registrado no repositório"}}

# Dimensões descritivas
ones = float(bits.mean())
runs = np.diff(np.flatnonzero(np.diff(np.concatenate(([2], bits, [2])))))
x = bits[: 1 << 20].astype(float) - bits[: 1 << 20].mean()
spec = np.abs(np.fft.rfft(x)) ** 2
top = np.argsort(spec[1:])[-5:][::-1] + 1
res["dimensoes"] = {
    "binaria": {"fracao_de_uns": round(ones, 6)},
    "sequencial": {"corridas": int(runs.size), "corrida_media": round(float(runs.mean()), 4), "corrida_max": int(runs.max())},
    "espectral": {"periodos_dominantes_em_bits_no_primeiro_Mbit": [round((1 << 20) / int(k), 3) for k in top],
                  "leitura": "período 8 = estrutura de byte do UTF-8; não é informação matemática"},
    "informacional": {"razao_zlib": round(len(zlib.compress(blob, 9)) / len(blob), 4)},
}


def sem_comentarios(seg):
    t = seg.decode('utf-8', errors='replace')
    t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    t = re.sub(r"--[^\n]*", "", t)
    return t.encode()


def feats(seg):
    b = np.unpackbits(np.frombuffer(seg, dtype=np.uint8))
    if b.size < 64:
        return None
    r = np.diff(np.flatnonzero(np.diff(np.concatenate(([2], b, [2])))))
    p = b.mean()
    H = 0 if p in (0, 1) else -(p * math.log2(p) + (1 - p) * math.log2(1 - p))
    return {"fracao_uns": float(p), "entropia_bit": H, "corrida_media": float(r.mean()),
            "razao_zlib": len(zlib.compress(seg, 9)) / len(seg), "comprimento_bits": float(b.size)}


import itertools
MODO = os.environ.get("MODO", "bruto")
grp = {"aberto": [], "provado": [], "outra_def": []}
for short, a, b, kind in spans:
    seg = blob[a:b] if MODO == "bruto" else sem_comentarios(blob[a:b])
    f = feats(seg)
    if f is None:
        continue
    nm = short.split('.')[-1]
    if nm in alvos and kind in ('def', 'abbrev'):
        grp["aberto"].append(f)
    elif kind in ('theorem', 'lemma'):
        grp["provado"].append(f)
    else:
        grp["outra_def"].append(f)


def auc(pos, neg):
    allv = sorted([(v, 1) for v in pos] + [(v, 0) for v in neg])
    rank, i = {}, 0
    ranks = [0.0] * len(allv)
    while i < len(allv):
        j = i
        while j < len(allv) and allv[j][0] == allv[i][0]:
            j += 1
        for k in range(i, j):
            ranks[k] = (i + j + 1) / 2
        i = j
    rp = sum(r for r, (v, l) in zip(ranks, allv) if l == 1)
    n1, n0 = len(pos), len(neg)
    return (rp - n1 * (n1 + 1) / 2) / (n1 * n0) if n1 and n0 else None


res["teste_posicional"] = {"modo": MODO, "n_abertos": len(grp["aberto"]), "n_provados": len(grp["provado"]), "auc": {}}
for k in ["fracao_uns", "entropia_bit", "corrida_media", "razao_zlib", "comprimento_bits"]:
    a = auc([f[k] for f in grp["aberto"]], [f[k] for f in grp["provado"]])
    res["teste_posicional"]["auc"][k] = None if a is None else round(a, 4)
# controle de comprimento: para cada aberto, os 10 segmentos de mesmo tipo de grupo com comprimento mais próximo
def pareado(ctrl, k=10):
    sel = []
    for f in grp["aberto"]:
        c = sorted(ctrl, key=lambda g: abs(g["comprimento_bits"] - f["comprimento_bits"]))[:k]
        sel += c
    return sel
for nome, ctrl in (("vs_teoremas_mesmo_comprimento", grp["provado"]), ("vs_outras_defs_mesmo_comprimento", grp["outra_def"])):
    sel = pareado(ctrl)
    res["teste_posicional"][nome] = {k: round(auc([f[k] for f in grp["aberto"]], [g[k] for g in sel]), 4)
                                     for k in ["fracao_uns", "entropia_bit", "corrida_media", "razao_zlib", "comprimento_bits"]}
res["teste_posicional"]["n_outras_defs"] = len(grp["outra_def"])
res["teste_posicional"]["leitura"] = ("AUC perto de 0,5 nas estatísticas de bits (fora o comprimento) = um enunciado aberto não deixa marca "
                                      "própria no fluxo de bits; o que o separa é o significado, que só o kernel julga")
json.dump(res, open(out, 'w'), ensure_ascii=False, indent=1)
print(json.dumps(res, ensure_ascii=False, indent=1))
