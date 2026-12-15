import {spawnSync} from 'node:child_process';
import {mkdirSync,readFileSync,writeFileSync,renameSync} from 'node:fs';
const dir='/data/formal/cognitive';mkdirSync(dir,{recursive:true});
const file=dir+'/decisions.json';let state={actions:{},history:[]};
try{state=JSON.parse(readFileSync(file,'utf8'));}catch(e){if(e.code!=='ENOENT')throw e;}
const actions=[
{id:'abstract_generation',file:'cognitive_abstract.mjs',priority:6},
{id:'conjecture_classification',file:'cognitive_conjectures.mjs',priority:5},
{id:'symbolic_generation',file:'cognitive_generate.mjs',priority:4},
{id:'synthesis',file:'proof_synthesis.mjs',priority:3},
{id:'dependencies',file:'dependency_candidates.mjs',priority:2},
{id:'review',file:'root_review_queue.mjs',priority:1}
];
const completed=new Set();
for(let step=0;step<actions.length;step++){
 const score=a=>a.priority+2/(1+(state.actions[a.id]?.attempts||0))-(state.actions[a.id]?.failures||0)+Math.min(3,state.actions[a.id]?.yield||0);
 const a=actions.filter(a=>!completed.has(a.id)).sort((a,b)=>score(b)-score(a))[0];
 completed.add(a.id);
 const r=spawnSync(process.execPath,['atk-kernel/mcnf/formal/'+a.file],{encoding:'utf8',timeout:480000,maxBuffer:8388608});
 const old=state.actions[a.id]||{attempts:0,failures:0};
 const reports=(r.stdout||'').split('\n').flatMap(line=>{try{return [JSON.parse(line)]}catch{return []}});
 const yieldCount=reports.reduce((n,x)=>n+(typeof x.verified==='number'?x.verified:x.verified===true?1:0)+(x.counts?.TRUE||0)+(x.counts?.FALSE||0),0);
 state.actions[a.id]={attempts:old.attempts+1,failures:old.failures+(r.status===0?0:1),yield:yieldCount};
 for(const report of reports)console.log(JSON.stringify(report));
 const event={action:a.id,score:score(a),exit:r.status,operational_success:r.status===0,verified_local_results:yieldCount,mathematical_truth:'UNKNOWN',terminal_certificate:false};
 state.history.push(event);state.history=state.history.slice(-1000);
 writeFileSync(dir+'/'+a.id+'.log',(r.stdout||'')+(r.stderr||''));
 writeFileSync(file+'.tmp',JSON.stringify(state,null,2));renameSync(file+'.tmp',file);
 console.log(JSON.stringify({event:'SD_MCC_DECISION',...event}));
}
