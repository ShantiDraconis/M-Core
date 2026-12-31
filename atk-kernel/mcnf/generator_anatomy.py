#!/usr/bin/env python3
"""Pinned exact declaration source + finite-graph obstructions; no mathematical independence claim."""
import collections,hashlib,json,re,sys
from pathlib import Path
from minimo_gerador_horn import closed_set,verify_model
ROOT=Path.cwd()
R=ROOT/'registro/nucleo_gerador_20261230'
O=ROOT/'registro/nucleo_gerador_delta_20261230'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    origin=json.loads((R/'GERADORES.json').read_text())
    graph=json.loads((R/'HORN_CANONICAL_1164.json').read_text())
    cert=json.loads((R/'SLICE_CERTIFICATE.json').read_text())
    rules=graph['rules'];facts=graph['facts'];allowed=set(cert['candidate_atoms'])
    base=set(closed_set(facts,rules))
    by=collections.defaultdict(list)
    for i,r in enumerate(rules):
        for p in r['premises']:by[p].append(i)
    records=[]
    for g in origin['generators']:
        a=g['legacy_atom'];n=a.split()[0];p=ROOT/('atk-kernel/'+n.rsplit('.',1)[0].replace('.','/')+'.lean')
        s=p.read_text();m=re.search(r'(?m)^(?:noncomputable )?(?:def|abbrev|structure|theorem|class) '+re.escape(n.rsplit('.',1)[1])+r'\b',s)
        assert m
        end=re.search(r'(?m)^(?:/-!|/--|def |noncomputable def |theorem |lemma |end |abbrev |structure |namespace |open )',s[m.end():])
        decl=s[m.start():m.end()+end.start() if end else len(s)].strip()
        # dependency incidence reach retains other premises; is not derivation.
        seen={a};queue=[a];reachable=set()
        while queue:
            u=queue.pop()
            for i in by[u]:
                reachable.add(i)
                v=rules[i]['conclusion']
                if v not in seen:seen.add(v);queue.append(v)
        derived=set(closed_set(facts,rules,[a]))-base
        b=next(z for z in cert['blocks'] if a in z['block'])
        v=set(closed_set(facts,rules,allowed-set(b['block'])))
        assert verify_model(facts,rules,allowed-set(b['block']),v)
        assert b['missing'] not in v
        records.append({**g,'exact_declaration_source':decl,'source_path':str(p.relative_to(ROOT)),
                        'source_sha256':sha(p),'source_line':s[:m.start()].count('\n')+1,
                        'separating_block':b,'valuation_false_atoms':sorted(set(cert['slice_atoms'])-v),
                        'direct_rule_indices':by[a], 'transitive_candidate_rule_indices':sorted(reachable),
                        'exact_new_finite_closure_from_seed':sorted(derived),
                        'status':'LEGACY_GRAPH_SCOPE_ONLY; mathematical independence unproved'})
    out={'pin':'34f5cddbf8cb51dea57aca6272a03b7fb2c82e22','graph_hash':sha(R/'HORN_CANONICAL_1164.json'),
         'scope':'Exact source signatures and finite graph incidences. Model/type atoms are not propositions. No invented parameter value. The full source supplies hypotheses and quantifiers; dependency reach is not entailment.',
         'generators':records}
    (O/'ANATOMIA_15.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
    catalog=ROOT/'atk-kernel/ATK/ParametricCatalog.lean'
    text=catalog.read_text();families=re.findall(r'\| \.(\w+) => \[([\s\S]*?)\]',text)
    assoc={'riemann':['O1','B10'],'beal':['Beal','B8'],'navierStokes':['O3'],'pnp':['PNP'],'bsd':['BSD','O7','L4'],'hodge':['L3','B5','O5'],'yangMills':['L5','B7','O8']}
    proofs={'riemann':{'numerador real':'ATK.ParametricCore.RH.neutral_six_relations','denominador real':'ATK.ParametricCore.RatioPair.value_scale'},
            'beal':{'numerador expoente x':'ATK.ParametricCore.Beal.exponent_six_iff_original','denominador expoente x':'ATK.ParametricCore.Beal.exponent_six_iff_original','numerador expoente y':'ATK.ParametricCore.Beal.exponent_six_iff_original','denominador expoente y':'ATK.ParametricCore.Beal.exponent_six_iff_original','numerador expoente z':'ATK.ParametricCore.Beal.exponent_six_iff_original','denominador expoente z':'ATK.ParametricCore.Beal.exponent_six_iff_original'},
            'navierStokes':{'defeito regularidade':'ATK.ParametricCore.NS.angular_six_residual_iff'},
            'pnp':{'orcamento':'ATK.ParametricCore.PNP.record_six_f','tempo execucao':'ATK.ParametricCore.PNP.record_six_divergence_iff'},
            'bsd':{'defeito coeficiente':'ATK.ParametricCore.BSD.refined_six_residual_iff'},
            'hodge':{'residuo':'ATK.ParametricCore.Hodge.six_coordinate_iff_algebraic','classe ciclo':'ATK.ParametricCore.Hodge.six_coordinate_iff_algebraic'},
            'yangMills':{'decaimento':'ATK.ParametricCore.YM.doeblin_six_budget_iff','defeito espectral':'ATK.ParametricCore.YM.doeblin_six_budget_iff'}}
    slots=[]
    for family,body in families:
        if family not in assoc:continue
        for j,(name,cls) in enumerate(re.findall(r'\("([^"]+)", \.(\w+)\)',body),1):
            proof=proofs.get(family,{}).get(name)
            # Distinguish variables, definitions and residual conditions; no numerical determination without proof.
            st='DERIVABLE_RELATION_WITH_GUARDS' if proof else ('GENUINELY_UNKNOWN_GLOBAL' if cls in {'residual','witness','eigensystem'} else ('FREE_TYPED_VARIABLE_OR_INPUT' if cls in {'numerator','denominator','vector','domain','initialCondition','boundaryCondition','function','tensor','discreteIndex','measure'} else 'TYPED_BUT_VALUE_UNDETERMINED'))
            slots.append({'native_id':{'family':family,'slot':j},'name':name,'class':cls,'candidate_generators':assoc[family],'status':st,'proof_reference':proof if proof else {'status':'NO_INDEPENDENT_PARAMETER_PRODUCER_IDENTIFIED'},'exact_value':{'status':'NOT_ASSIGNED_BY_CATALOG'},'global_scalar_theta_correspondence':{'status':'NOT_PROVED'}})
    assert len(slots)==186, len(slots)
    (O/'PARAMETROS_186_NATIVE_ASSOCIATIONS.json').write_text(json.dumps({'source':str(catalog.relative_to(ROOT)),'source_sha256':sha(catalog),'counts':dict(collections.Counter(x['status'] for x in slots)),'scope':'Candidate family correspondence, native typed catalog; T001...T186 anonymous scalar model not equated to heterogeneous native parameters. Fixed conjecture parameters only comparison; no numerical value manufactured. Proof references identify existing relation producers, not universal residual closures.','slots':slots},ensure_ascii=False,indent=2)+'\n')
    print('generators',len(records),'slots',len(slots),collections.Counter(x['status'] for x in slots))
if __name__=='__main__':main()
