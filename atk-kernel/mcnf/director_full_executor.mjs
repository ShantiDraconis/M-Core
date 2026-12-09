#!/usr/bin/env node
import {readFileSync,writeFileSync,mkdirSync,existsSync} from 'node:fs';
import {spawnSync,execFileSync} from 'node:child_process';
import {resolve,isAbsolute,dirname} from 'node:path';
import {fileURLToPath} from 'node:url';

function makePlan(reg, work, gates, obligations) {
  const roles=reg.roles, tasks=work.tasks, ob=obligations.obligations;
  const expected=[...Array.from({length:112},(_,i)=>'A'+String(i+1).padStart(2,'0')),...Array.from({length:16},(_,i)=>'W'+String(i+1).padStart(2,'0')),...Array.from({length:14},(_,i)=>'J'+String(i+1).padStart(2,'0')),...Array.from({length:12},(_,i)=>'SDX'+String(i+1).padStart(2,'0'))];
  const unique=(a)=>new Set(a).size===a.length;
  if(roles.length!==154||!unique(roles.map(r=>r.id))||expected.some(id=>!roles.some(r=>r.id===id)))throw Error('Incomplete role registry');
  if(tasks.length!==34||!unique(tasks.map(t=>t.id)))throw Error('Incomplete mission registry');
  if(gates.lines.length!==7||!unique(gates.lines.map(l=>l.id))||!unique(ob.map(o=>o.id)))throw Error('Invalid gate registry');
  const lanes=gates.lines.map(l=>l.id);
  const current=new Set(gates.lines.flatMap(l=>[...l.obligations,...l.bridges,...(l.linking?[l.linking]:[])]));
  if([...current].some(id=>!ob.some(o=>o.id===id)))throw Error('Unmapped obligation');
  const transfer={
  A95:'Test structural invariants of translation; no linguistic analogy counts as proof.',
  A96:'Distinguish underdetermined inverse problems from uniquely identifiable structures.',
  A97:'Test formal language recognition and explicit complexity bounds.',
  A98:'Construct finite grammars and distinguish them from arbitrary NP languages.',
  A99:'Trace source provenance and exact mathematical statement changes.',
  A100:'Check PDE scale and dimensional consistency; no empirical simulation implies regularity.',
  A101:'Derive energy budget identities and distinguish finite from infinite-time controls.',
  A102:'Investigate conservation and bounded-resource arguments with exact hypotheses.',
  A103:'Test discrete-to-continuum geometry and identify missing compactness.',
  A104:'Investigate numerical stability versus continuum proof, with certified error bounds.',
  A105:'Test operator spectral and signal decomposition analogies with explicit correspondence.',
  A106:'Study wave operators and spectral counterexamples; no physical analogy proves YM.',
  A107:'Examine finite-state reachability and distinguish it from universal complexity.',
  A108:'Coordinate dependency DAG, artifact ownership and bounded execution.',
  A109:'Test logical sequencing and hidden dependencies; not a proof substitute.',
  A110:'Investigate dynamical systems compactness and explicit counterexamples.',
  A111:'Examine algorithmic search limits and quantifier order.',
  A112:'Improve reproducibility of proof explanations, not mathematical status.'
  };
  const order=['W01','SDX12','SDX06','SDX08',...roles.filter(r=>/^A0[1-7]$/.test(r.id)).map(r=>r.id),...roles.filter(r=>/^A\d+$/.test(r.id)&&Number(r.id.slice(1))>7&&r.id!=='A21').map(r=>r.id),...roles.filter(r=>/^W\d+$/.test(r.id)&&r.id!=='W01').map(r=>r.id),...roles.filter(r=>/^J\d+$/.test(r.id)).map(r=>r.id),'SDX01','SDX02','SDX03','SDX04','SDX05','SDX07','SDX10','SDX11','A21','SDX09'];
  if(order.length!==154||!unique(order)||expected.some(id=>!order.includes(id)))throw Error('Invalid dispatch order');
  const jobs=order.map((id,index)=>{
    const r=roles.find(x=>x.id===id),n=Number(id.slice(1));
    const lane=/^A0[1-7]$/.test(id)?lanes[n-1]:/^A\d+$/.test(id)&&n>=43&&n<=70?lanes[Math.floor((n-43)/4)]:null;
    const ls=lane?gates.lines.filter(l=>l.id===lane):gates.lines;
    const selected=lane?tasks.filter(t=>t.line===lane):tasks;
    return {id,index,role:r.nome,mission:r.mission||r.nome,capabilities:r.features||[],target:r.target||null,output:r.output||null,lane:lane||'cross-cutting',transfer:transfer[id]||null,tasks:selected.map(t=>({id:t.id,goal:t.goal,deliverable:t.deliverable||null})),terminal_targets:ls.map(l=>({id:l.id,statement:l.statement_root,producer:l.producer,obligations:l.obligations,link:l.linking})),contract:'Produce a distinct mathematical derivation, candidate proof, explicit counterexample, or first unresolved inference. For interdisciplinary roles give a rigorous transferable proposition or explain why none applies. Do not infer certificate from research output. Cite exact source, hypotheses and scope. Never deploy or start CI.'};
  });
  const inventory=[
    ...ob.map(o=>({id:o.id,kind:o.kind,problem:o.problem,statement:o.lean,recorded_status:o.status,proof_theorem:o.proof_theorem||null,required_in_current_manifest:current.has(o.id),historical_or_alternative:!current.has(o.id),fresh_certificate:false})),
    ...gates.lines.map(l=>({id:l.id,kind:'TERMINAL',statement:l.statement_root,theorem:l.gate_theorem,file:l.gate_file,fresh_certificate:false})),
    ...gates.lines.flatMap(l=>(l.subgates||[]).map(s=>({id:s.id,kind:'SUBGATE',statement:s.statement_root,theorem:s.gate_theorem,file:s.gate_file,fresh_certificate:false}))),
    ...[['VERDE_FIEL',gates.universal_green_fiel],['FINAL_ROOT',gates.final_root]].map(([id,g])=>({id,kind:'COMPOSITION',statement:g.statement_root,theorem:g.gate_theorem,file:g.gate_file,fresh_certificate:false}))
  ];
  return {jobs,inventory,counts:{roles:jobs.length,missions:tasks.length,obligations:ob.length,terminal:gates.lines.length,subgates:gates.lines.flatMap(l=>l.subgates||[]).length},certificate_issued:false};
}
function validateResponse(job,x){
  if(!x||x.agent_id!==job.id||!['candidate','counterexample','blocked','not_applicable'].includes(x.result_type)||typeof x.statement!=='string'||!x.statement.trim()||!Array.isArray(x.assumptions)||!Array.isArray(x.dependencies)||typeof x.derivation!=='string'||!x.derivation.trim()||typeof x.first_unresolved!=='string'||!x.first_unresolved.trim())throw Error('Invalid worker packet');
  if(x.result_type==='not_applicable'&&!job.transfer)throw Error('Only transfer role can report not_applicable');
  if(x.result_type==='candidate'&&typeof x.lean_candidate!=='string')throw Error('Missing candidate Lean source');
  return {agent_id:job.id,result_type:x.result_type,statement:x.statement,assumptions:x.assumptions,dependencies:x.dependencies,derivation:x.derivation,first_unresolved:x.first_unresolved,lean_candidate:x.lean_candidate||null,worker_claim_only:true,certificate_issued:false};
}
function budgetPolicy(c){
  if(!c||!Number.isSafeInteger(c.remaining_budget_microusd)||c.remaining_budget_microusd<1||c.remaining_budget_microusd>50000000||!Number.isSafeInteger(c.max_cost_per_call_microusd)||c.max_cost_per_call_microusd<1||!Number.isInteger(c.max_jobs)||c.max_jobs<1||c.max_jobs>154||!Number.isInteger(c.timeout_ms)||c.timeout_ms<1000||c.timeout_ms>300000||typeof c.enforced_provider_cap_reference!=='string'||!c.enforced_provider_cap_reference.trim())throw Error('Explicit externally enforced provider cap and bounded budget required');
  return Math.min(c.max_jobs,Math.floor(c.remaining_budget_microusd/c.max_cost_per_call_microusd));
}

const root=resolve(dirname(fileURLToPath(import.meta.url)),'..');
const pinned={"mcnf/director_team.json":"0f93393a37ba6f1223516c23256a8cb81e4008d8","mcnf/director_workload.json":"faecf3458635266d3ea84e7fe96dcf2fede055c2","scripts/terminal_gates.json":"365a109cc824b918329e8242cce67b9e743aca2a","scripts/obligations.json":"3d74770dbbaf0f4d5aa995ca0bead0ad781664d6"};
const read=p=>JSON.parse(readFileSync(resolve(root,p),'utf8'));
for(const [p,h] of Object.entries(pinned)){if(execFileSync('git',['hash-object',resolve(root,p)],{encoding:'utf8'}).trim()!==h)throw Error('Registry changed: '+p);}
const plan=makePlan(read('mcnf/director_team.json'),read('mcnf/director_workload.json'),read('scripts/terminal_gates.json'),read('scripts/obligations.json'));
const [cmd,...args]=process.argv.slice(2);
const print=x=>console.log(JSON.stringify(x,null,2));
if(cmd==='plan')print(plan);
else if(cmd==='preflight'){
 const lean=spawnSync('lake',['env','lean','--version'],{cwd:root,encoding:'utf8',timeout:30000});
 print({lean_available:lean.status===0,lean_version:lean.stdout?.trim()||null,error:lean.error?.message||lean.stderr||null,worker_ready:false,certificate_issued:false});
 process.exitCode=lean.status===0?0:1;
}else if(cmd==='run'){
 const [worker,policyPath,outDir]=args;
 if(!worker||!isAbsolute(worker)||!policyPath||!outDir)throw Error('run ABSOLUTE_WORKER POLICY_JSON NEW_OUTPUT_DIR');
 const config=JSON.parse(readFileSync(policyPath,'utf8')),count=budgetPolicy(config);
 if(count<1)throw Error('Insufficient remaining budget');
 const lean=spawnSync('lake',['env','lean','--version'],{cwd:root,encoding:'utf8',timeout:30000});
 if(lean.status!==0)throw Error('Lean preflight failed; no worker calls');
 const dir=resolve(outDir);if(existsSync(dir))throw Error('Output directory must be new');mkdirSync(dir,{recursive:true});
 let records=[],reserved=0;const env=Object.fromEntries((config.worker_env_allowlist||[]).filter(k=>typeof k==='string'&&Object.hasOwn(process.env,k)).map(k=>[k,process.env[k]]));
 for(const job of plan.jobs.slice(0,count)){
   reserved+=config.max_cost_per_call_microusd;
   const context=records.map(r=>({agent_id:r.agent_id,result_type:r.result?.result_type||'failed',first_unresolved:r.result?.first_unresolved||r.error||null})).slice(-20);
   const r=spawnSync(worker,[],{cwd:dir,env:{PATH:process.env.PATH||'',...env},input:JSON.stringify({...job,prior_results:context}),encoding:'utf8',timeout:config.timeout_ms,maxBuffer:4*1024*1024,shell:false});
   let record={agent_id:job.id,worker_exit:r.status,error:r.error?.message||null,stderr:r.stderr||'',result:null,certificate_issued:false};
   try{if(r.status!==0)throw Error('Worker exited '+r.status);record.result=validateResponse(job,JSON.parse(r.stdout));}catch(e){record.error=String(e);}
   writeFileSync(resolve(dir,job.id+'.json'),JSON.stringify(record,null,2),{flag:'wx'});records.push(record);
   if(record.error)break; // no automatic retry
 }
 const summary={planned:154,dispatched:records.length,valid_worker_responses:records.filter(r=>r.result).length,remaining:154-records.length,reserved_microusd:reserved,provider_cap_reference:config.enforced_provider_cap_reference,external_cap_independently_verified:false,certificate_issued:false,FINAL_ROOT:null,scope:'External worker responses are unverified. No automatic candidate execution or source promotion.'};
 writeFileSync(resolve(dir,'summary.json'),JSON.stringify(summary,null,2),{flag:'wx'});print(summary);
}else throw Error('plan | preflight | run ABSOLUTE_WORKER POLICY_JSON NEW_OUTPUT_DIR');
