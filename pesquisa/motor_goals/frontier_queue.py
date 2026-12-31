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
MODULE='ATK.ExactGlobalFrontierReducedEight'

def plan(spec,pin,include_open=False):
    fields=spec.get('fields',[])
    if len(fields)!=len(EXPECTED) or set(x.get('id') for x in fields)!=set(EXPECTED):
        raise ValueError('frontier ID mismatch')
    for x in fields:
        if x['target']!=EXPECTED[x['id']] or x.get('certified_candidate') is not None or x.get('dependencies')!=[]:
            raise ValueError('untrusted target/candidate/dependency change')
    def node(id,target,proof=None):
        d={'id':id,'target':target,'imports':[MODULE,'ATK.NSClassicalConsumers','ATK.RHRationalTerminalBridge'],'dependencies':[],'pin':pin['fingerprint']}
        if proof is not None:d['attempts']=[{'polarity':'prove','proof':proof}]
        return d
    nodes=[
        node('Known_B3','ATK.Termos.NS.ponteB3 ATK.LigacaoNS.modeloNS','ATK.NSClassicalConsumers.b3_exact_four_producers'),
        node('Known_NSUnicidade','ATK.NSReducao.Unicidade','ATK.NSClassicalConsumers.unicidade'),
        node('Known_NSContinuacao','ATK.NSReducao.Continuacao','ATK.NSClassicalConsumers.continuacao'),
        node('Known_NSEnergia','ATK.NSReducao.DesigualdadeEnergia','ATK.NSClassicalConsumers.desigualdadeEnergia'),
        node('Transport_RHRational','ATK.Universal.RH.SemanticBridge ATK.RHRationalTerminalBridge.q ATK.RHRationalTerminalBridge.Converges RiemannHypothesis','ATK.RHRationalTerminalBridge.bridge'),
        node('Known_B4','ATK.Termos.PNP.ponteB4 ATK.ModeloPNP.modeloPNP ATK.ModeloPNP.SAT','ATK.ObligationsClosed.B4'),
        node('Known_MW','ATK.LigacaoBSD.MordellWeil','ATK.MordellWeilGeral.mordellWeil'),
        node('Transport_Modularity','ATK.Termos.BSD.produtorO7 ATK.BSDRefinada.modeloCompleto → ATK.LigacaoBSD.Modularidade','ATK.BSDContinuationBound.modularidade_of_refined'),
        node('Transport_OS3','ATK.YMOS.YM_OS_SemOS3 → ATK.YMOS.YM_OS','ATK.YMOS.ym_os_iff_semOS3.mpr'),
        node('Transport_Haar','ATK.YMOS.YM_OS_OneHaar → ATK.YMOS.YM_OS','ATK.YMOS.ym_os_iff_oneHaar.mpr'),
        node('Transport_NS','ATK.NSEnergySafeEntry.HighDataReach → ATK.Termos.NS.produtorO3 ATK.LigacaoNS.modeloNS','ATK.NSEnergySafeEntry.O3_iff_high_data_reach.mpr'),
        node('Transport_Beal','ATK.BealPowerTwoResidual.ExclusaoResidualPowerTwo → ATK.Termos.Beal.produtor','fun h => ATK.Termos.Beal.exato.mpr (ATK.BealPowerTwoResidual.beal_iff_residual_power_two.mpr h)'),
        node('Transport_Hodge','∀ (C : ATK.HodgeOficial.ConstrucoesHodge), ATK.HodgeOficial.Coerente C → ATK.ExactGlobalFrontierOS.HodgeRemainingAfterPoint C → ATK.HodgeOficial.HodgeOficial C','fun C hC h => (ATK.HodgeOfficialResidual.hodgeOficial_iff_nonzero_remaining hC).mpr ((ATK.ExactGlobalFrontierOS.hodgeRemainingAfterPoint_iff hC).mp h)'),
        node('Conditional_Global','∀ (C : ATK.HodgeOficial.ConstrucoesHodge), ATK.HodgeOficial.Coerente C → ATK.ExactGlobalFrontierOS.ReducedEight C → ∀ i, MCore.Terminal.seteEnunciadosOS C i','fun C hC w => ATK.ExactGlobalFrontierOS.closedMathOS ((ATK.ExactGlobalFrontierOS.reducedFour_iff hC).mp ((ATK.ExactGlobalFrontierOS.reducedSix_iff hC).mp (ATK.ExactGlobalFrontierOS.reducedSeven_iff.mp (ATK.ExactGlobalFrontierOS.reducedEight_iff.mp w))))')]
    queue=[]
    for f in fields:
        ctx=f['id'].startswith('hodge')
        queue.append({'id':f['id'],'target':f['target'],'status':'BLOCKED_FAITHFUL_HODGE_CONTEXT' if ctx else 'OPEN_PROOF_REQUIRED','research_state':f['research_state']})
        reductions={
          'ymOS':('ATK.YMOS.YM_OS_OneHaar','ATK.YMOS.ym_os_iff_oneHaar.mpr {{Goal_ymOSReduced}}'),
          'ns':('ATK.NSEnergySafeEntry.HighDataReach','ATK.NSEnergySafeEntry.O3_iff_high_data_reach.mpr {{Goal_nsReduced}}'),
          'beal':('ATK.BealPowerTwoResidual.ExclusaoResidualPowerTwo','ATK.Termos.Beal.exato.mpr (ATK.BealPowerTwoResidual.beal_iff_residual_power_two.mpr {{Goal_bealReduced}})')}
        if f['id'] in reductions:
            goal,term=reductions[f['id']]
            queue[-1]['research_target']=goal
            queue[-1]['transport']=term
            if include_open:
                reduced_id='Goal_'+f['id']+'Reduced'
                nodes.append(node(reduced_id,goal))
                original=node('Goal_'+f['id'],f['target'],term)
                original['dependencies']=[reduced_id];nodes.append(original)
        elif include_open and not ctx:nodes.append(node('Goal_'+f['id'],f['target']))
    return {'schema':'terminal-frontier-plan-v1','queue':queue,'contextual_queue':[{'id':'Hodge_joint_residual','target':'ATK.ExactGlobalFrontierOS.HodgeRemainingAfterPoint C','requires':['faithful C : ATK.HodgeOficial.ConstrucoesHodge','ATK.HodgeOficial.Coerente C'],'consumers':['hodgeKnown','hodgeMiddle'],'status':'BLOCKED_FAITHFUL_HODGE_CONTEXT'}],'graph':{'pin':pin,'nodes':nodes},'terminal_witnesses':0,'ledger_auto_update':False}

def main():
    p=argparse.ArgumentParser();p.add_argument('--manifest',type=pathlib.Path,default=pathlib.Path(__file__).with_name('terminal_frontier_os.json'));p.add_argument('--lean',required=True,type=pathlib.Path);p.add_argument('--search-path',action='append',required=True);p.add_argument('--store',required=True,type=pathlib.Path);p.add_argument('--include-open',action='store_true');p.add_argument('--timeout',type=int,default=45);a=p.parse_args()
    spec=json.loads(a.manifest.read_text());pin=environment_pin(a.lean,a.search_path);result=plan(spec,pin,a.include_open);a.store.mkdir(parents=True,exist_ok=True);(a.store/'frontier_plan.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n');r=run_graph(result['graph']['nodes'],lean=a.lean,search_paths=a.search_path,store=a.store,pin=pin,timeout=a.timeout);print(json.dumps({'queue':len(result['queue']),'conditional_nodes':{k:v['status'] for k,v in r['nodes'].items()},'ledger_auto_update':False,'terminal_witnesses':0},indent=2))
if __name__=='__main__':main()
