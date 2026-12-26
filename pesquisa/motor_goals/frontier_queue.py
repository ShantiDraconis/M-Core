"""Exact OS frontier adapter for existing typed DAG, no ledger mutation.
The frozen targets are copied from ATK.ExactGlobalFrontierOS.Frontier.
Only locally authored known proofs are emitted by default; the eight closed
open targets may be explored explicitly. Hodge needs a genuine concrete C.
"""
import argparse, json, pathlib
from dag_synthesis import environment_pin, run_graph
EXPECTED={
  "rh": "ATK.Termos.RH.produtor",
  "beal": "ATK.Termos.Beal.produtor",
  "ns": "ATK.Termos.NS.produtorO3 ATK.LigacaoNS.modeloNS",
  "pnp": "ATK.Termos.PNP.produtorO4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT",
  "bsdLow": "ATK.Termos.BSD.ponteB6 ATK.BSDRefinada.modeloCompleto",
  "bsdHigh": "ATK.Termos.BSD.produtorO6 ATK.BSDRefinada.modeloCompleto",
  "bsdRefined": "ATK.Termos.BSD.produtorO7 ATK.BSDRefinada.modeloCompleto",
  "hodgeKnown": "ATK.Termos.Hodge.ponteB5 (ATK.HodgeOficial.modelo C)",
  "hodgeMiddle": "ATK.Termos.Hodge.produtorO5 (ATK.HodgeOficial.modelo C)",
  "ymOS": "ATK.YMOS.YM_OS"
}
MODULE='ATK.ExactGlobalFrontierOSReducedYM'

def plan(spec,pin,include_open=False):
    fields=spec.get('fields',[])
    if len(fields)!=len(EXPECTED) or set(x.get('id') for x in fields)!=set(EXPECTED):
        raise ValueError('frontier ID mismatch')
    for x in fields:
        if x['target']!=EXPECTED[x['id']] or x.get('certified_candidate') is not None or x.get('dependencies')!=[]:
            raise ValueError('untrusted target/candidate/dependency change')
    def node(id,target,proof=None):
        d={'id':id,'target':target,'imports':[MODULE],'dependencies':[],'pin':pin['fingerprint']}
        if proof is not None:d['attempts']=[{'polarity':'prove','proof':proof}]
        return d
    nodes=[
        node('Known_B3','ATK.Termos.NS.ponteB3 ATK.LigacaoNS.modeloNS','ATK.NSCriterio.criterio'),
        node('Known_B4','ATK.Termos.PNP.ponteB4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT','ATK.ObligationsClosed.B4'),
        node('Known_MW','ATK.LigacaoBSD.MordellWeil','ATK.MordellWeilGeral.mordellWeil'),
        node('Transport_Modularity','ATK.Termos.BSD.produtorO7 ATK.BSDRefinada.modeloCompleto → ATK.LigacaoBSD.Modularidade','ATK.BSDContinuationBound.modularidade_of_refined'),
        node('Transport_OS3','ATK.YMOS.YM_OS_SemOS3 → ATK.YMOS.YM_OS','ATK.YMOS.ym_os_iff_semOS3.mpr'),
        node('Conditional_Global','∀ (C : ATK.HodgeOficial.ConstrucoesHodge), ATK.ExactGlobalFrontierOS.Frontier C → ∀ i, MCore.Terminal.seteEnunciadosOS C i','fun C w => ATK.ExactGlobalFrontierOS.closedMathOS w')]
    queue=[]
    for f in fields:
        ctx=f['id'].startswith('hodge')
        queue.append({'id':f['id'],'target':f['target'],'status':'BLOCKED_FAITHFUL_HODGE_CONTEXT' if ctx else 'OPEN_PROOF_REQUIRED','research_state':f['research_state']})
        if f['id']=='ymOS':
            queue[-1]['research_target']='ATK.YMOS.YM_OS_SemOS3'
            queue[-1]['transport']='ATK.YMOS.ym_os_iff_semOS3.mpr'
            if include_open:
                nodes.append(node('Goal_ymOSReduced','ATK.YMOS.YM_OS_SemOS3'))
                original=node('Goal_ymOS',f['target'],'ATK.YMOS.ym_os_iff_semOS3.mpr {{Goal_ymOSReduced}}')
                original['dependencies']=['Goal_ymOSReduced'];nodes.append(original)
        elif include_open and not ctx:nodes.append(node('Goal_'+f['id'],f['target']))
    return {'schema':'terminal-frontier-plan-v1','queue':queue,'graph':{'pin':pin,'nodes':nodes},'terminal_witnesses':0,'ledger_auto_update':False}

def main():
    p=argparse.ArgumentParser();p.add_argument('--manifest',type=pathlib.Path,default=pathlib.Path(__file__).with_name('terminal_frontier_os.json'));p.add_argument('--lean',required=True,type=pathlib.Path);p.add_argument('--search-path',action='append',required=True);p.add_argument('--store',required=True,type=pathlib.Path);p.add_argument('--include-open',action='store_true');p.add_argument('--timeout',type=int,default=45);a=p.parse_args()
    spec=json.loads(a.manifest.read_text());pin=environment_pin(a.lean,a.search_path);result=plan(spec,pin,a.include_open);a.store.mkdir(parents=True,exist_ok=True);(a.store/'frontier_plan.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');r=run_graph(result['graph']['nodes'],lean=a.lean,search_paths=a.search_path,store=a.store,pin=pin,timeout=a.timeout);print(json.dumps({'queue':len(result['queue']),'conditional_nodes':{k:v['status'] for k,v in r['nodes'].items()},'ledger_auto_update':False,'terminal_witnesses':0},indent=2))
if __name__=='__main__':main()
