import re,sys
s=open(sys.argv[1]).read()
for n in ['ATK.Terminal.RH.produtor','ATK.Terminal.RH.terminal','ATK.NecessidadeRH.rh_iff_DN','riemannHypothesis']:
    m=re.search(r"'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",s)
    if not m or not set(x.strip() for x in m[1].split(',')) <= {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('Missing or invalid axioms: '+n)
print('RH_AXIOMS_PASS')
