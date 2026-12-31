#!/usr/bin/env python3
"""A separate native-target finite certificate. Legacy graph is not rewritten."""
import hashlib,json,sys
from collections import defaultdict
from pathlib import Path
from minimo_gerador_horn import minimum,closed_set,verify_model

def main():
    raw=Path(sys.argv[1]).read_bytes()
    x=json.loads(raw)
    fam=[f for f in x['families'] if f['situacao'].startswith('RESIDUAL')]
    remove={'L3','L4','L5','B8','B10'}
    ground={'ATK.Conditional.Hodge.KnownCases':'ATK.Conditional.Hodge.KnownCases H',
            'ATK.Conditional.Hodge.MiddleCodimension':'ATK.Conditional.Hodge.MiddleCodimension H',
            'ATK.Conditional.YangMills.ConstructiveYM4D':'ATK.Conditional.YangMills.ConstructiveYM4D Y',
            'ATK.Conditional.YangMills.OSReconstruction':'ATK.Conditional.YangMills.OSReconstruction Y',
            'ATK.Conditional.NavierStokes.EnstrophyAPrioriBound':'ATK.Conditional.NavierStokes.EnstrophyAPrioriBound ATK.LigacaoNS.modeloNS'}
    assert all(k not in x['facts'] and not any(r['conclusion']==k or k in r['premises'] for r in x['rules']) for k in ground)
    by={f['id']:ground.get(f['no'],f['no']) for f in fam if f['id'] not in remove}
    cands=set(by.values())
    targets={by[z] for z in ('RH','O2','O3','O4','B6','O6','O7','B5','O5','B7','O8')}
    result=minimum(x['facts'],x['rules'],cands,targets)
    blocks=[{by[z]} for z in ('O7','B5','O5','O3','O8','B7')]+[{by[z] for z in b} for b in [('RH','O1','O1m'),('Beal','O2'),('PNP','O4'),('BSD','B6','O6')]]
    for b in blocks:
        model=set(closed_set(x['facts'],x['rules'],cands-b))
        assert targets-model and verify_model(x['facts'],x['rules'],cands-b,model)
        assert all(not b&bb for bb in blocks if b != bb)
    assert result['minimum']==len(blocks)
    labels=defaultdict(list)
    for k,a in by.items():labels[a].append(k)
    result.update(input_sha256=hashlib.sha256(raw).hexdigest(),atom_labels=labels,
                  target_atoms=sorted(targets),separating_blocks=[sorted(b) for b in blocks],
                  scope='Finite graph with native target selection. H/Y fixed abstract parameters; no proof of mathematical independence; original legacy minimum preserved.',
                  omitted_legacy_labels=sorted(remove),grounded_isolated_symbols=ground)
    Path(sys.argv[2]).write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print('native target count',len(targets),'minimum',result['minimum'],'winners',len(result['minimum_sets']))
if __name__=='__main__':main()
