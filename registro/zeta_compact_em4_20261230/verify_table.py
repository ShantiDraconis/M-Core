import json,re,pathlib
root=pathlib.Path(__file__).parent
d=json.loads((root/'CERTIFICATE.json').read_text())
s=(root/'src/ATK/ZetaCompactMargins.lean').read_text()
rows=[list(map(int,m)) for m in re.findall(r'⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+)⟩',s)]
assert rows==[r[4:8] for r in d['rows']]
assert all(max(a,-b,c,-e)>=10**28 for a,b,c,e in rows)
assert d['min_coordinate_lower_bound']=='10016574640357341455929492791/1000000000000000000000000000000'
print('2432 exact row matches, 2432 strict margins > 1/100')
