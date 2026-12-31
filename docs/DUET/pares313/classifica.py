# Classificação dos 1.245 pares ativos do hipergrafo do M-private #313 (InteractionHypergraph540.json).
import json, itertools, collections, sys
H = json.load(open(sys.argv[1])); L = json.load(open(sys.argv[2]))['rows']
st = lambda r: (r.get('validation', {}).get('status') if isinstance(r.get('validation'), dict) else r.get('validation'))
act = lambda i: st(L[i-1]) == 'UNVERIFIED'
pairs = set()
for h in H['shared_fragment_hyperedges']:
    ids = sorted({x['id'] for x in h['refs'] if act(x['id'])})
    pairs.update(itertools.combinations(ids, 2))
B = 3000175000000
iv = {1278: ('rhate', 332800), 1279: ('nareta', 332800, 342471), 1498: ('nareta', 342471, 342471.5),
      1420: ('conta', 342471.5, 462471.5), 1422: ('conta', 462471.5, 582471.5), 1424: ('conta', 582471.5, 702471.5),
      1426: ('conta', 702471.5, 822471.5), 2128: ('conta', 335583.396935101093095, 335586.100401896311926)}
import re
src = open(sys.argv[4]).read()
bounds = [(l, int(a) - B, int(b) - B) for l, a, b in
          re.findall(r'def JanelaContinuacao2026([a-z]+) : Prop := JanelaNaReta (\d+) (\d+)', src)]
for i, r in enumerate(L, 1):
    h = r['hypothesis'].strip()
    if h.startswith('Continuacao.JanelaContinuacao2026') and act(i):
        l = h.split('2026')[1]
        a, b = next((a, b) for (ll, a, b) in bounds if ll == l)
        iv[i] = ('nareta', a, b)
def classe(a, b):
    A, Bb = iv.get(a), iv.get(b)
    s = {a, b}
    if A and Bb:
        ta, tb = A[0], Bb[0]
        if ta == tb == 'nareta':
            if A[2] == Bb[1] or Bb[2] == A[1]: return 'COMPOSICAO'
            if (A[1] <= Bb[1] and Bb[2] <= A[2]) or (Bb[1] <= A[1] and A[2] <= Bb[2]): return 'IMPLICACAO'
            return 'SO_MATERIAL'
        if {ta, tb} == {'rhate', 'nareta'}:
            R, N = (A, Bb) if ta == 'rhate' else (Bb, A)
            return 'COMPOSICAO' if N[1] == R[1] else 'SO_MATERIAL'
        if ta == tb == 'conta':
            return 'COMPOSICAO' if (A[2] == Bb[1] or Bb[2] == A[1]) else 'SO_MATERIAL'
        return 'SO_MATERIAL'
    if s <= {716, 786, 790, 1508}: return 'CONTAMINADO_FONTE'
    if s == {901, 2379}: return 'NEGACAO'
    if 2217 in s: return 'NAO_TESTAVEL'
    return 'SO_MATERIAL'
out = [{'par': [a, b], 'classe': classe(a, b)} for a, b in sorted(pairs)]
c = collections.Counter(o['classe'] for o in out)
print(len(out), dict(c))
json.dump({'fonte': 'M-private #313 universe/mcdo/InteractionHypergraph540.json', 'pares': len(out),
           'contagem': dict(c), 'pares_classificados': out}, open(sys.argv[3], 'w'), ensure_ascii=False, indent=1)
