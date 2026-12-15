#!/usr/bin/env node
import {readFileSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
function compare(base,refs){
 const paths=new Map(base.files.map(f=>[f.path,f.oid])),objects=new Set(paths.values()),byOid=new Map(),conflicts=[];
 for(const ref of refs)for(const f of ref.files){
  if(paths.get(f.path)===f.oid)continue;
  const source={repo:ref.repo,ref:ref.ref,commit:ref.sha,path:f.path,oid:f.oid};
  if(paths.has(f.path)){conflicts.push({...source,base_oid:paths.get(f.path)});continue;}
  if(objects.has(f.oid))continue;
  if(!byOid.has(f.oid))byOid.set(f.oid,[]);
  byOid.get(f.oid).push(source);
 }
 return {new_content:[...byOid].map(([oid,sources])=>({oid,sources})),conflicts,scope:"content triage only; mathematical compatibility not verified"};
}
function plan(goal,routes,observed,budget=2000){
 if(typeof goal!=="string"||!goal||!Array.isArray(routes)||!Array.isArray(observed)||!Number.isInteger(budget)||budget<1)throw Error("invalid input");
 const by=new Map(),ids=new Set();
 for(const r of routes){
  if(!r.id||ids.has(r.id)||typeof r.conclusion!=="string"||!Array.isArray(r.premises)||!r.premises.every(p=>typeof p==="string")||!r.source)throw Error("invalid route");
  ids.add(r.id);if(!by.has(r.conclusion))by.set(r.conclusion,[]);by.get(r.conclusion).push(r);
 }
 const assumed=new Set(observed),seen={count:0,truncated:false};
 function visit(g,stack){
  if(++seen.count>budget){seen.truncated=true;return [{missing:[g],routes:[],reason:"budget"}];}
  if(assumed.has(g))return [{missing:[],routes:[],reason:"supplied observation (not authenticated)"}];
  if(stack.includes(g))return [{missing:[g],routes:[],reason:"cycle"}];
  const all=[{missing:[g],routes:[],reason:"direct obligation"}];
  for(const r of by.get(g)||[]){
   let partial=[{missing:[],routes:[r.id],reason:"candidate route"}];
   for(const p of r.premises){
    const sub=visit(p,[...stack,g]);
    partial=partial.flatMap(a=>sub.map(b=>({missing:[...new Set([...a.missing,...b.missing])].sort(),routes:[...new Set([...a.routes,...b.routes])],reason:"candidate route"}))).sort((a,b)=>a.missing.length-b.missing.length||a.routes.length-b.routes.length).slice(0,32);
   }
   all.push(...partial);
   if(seen.count>budget)break;
  }
  return all.sort((a,b)=>a.missing.length-b.missing.length||a.routes.length-b.routes.length).slice(0,32);
 }
 return {goal,alternatives:visit(goal,[]),steps:seen.count,truncated:seen.truncated,certificate_issued:false,scope:"hypothetical route planning only; no proof terms or authenticated observations"};
}
const git=(cwd,args)=>execFileSync('git',['-C',cwd,...args],{encoding:'utf8',maxBuffer:128*1024*1024});
function scan(cwd){
 const cache=new Map();
 return git(cwd,['for-each-ref','--format=%(refname)%09%(objectname)','refs/heads','refs/remotes']).trim().split('\n').filter(Boolean).map(row=>{
  const [ref,sha]=row.split('\t');
  if(!cache.has(sha)){
   const files=git(cwd,['ls-tree','-r','-z',sha]).split('\0').filter(Boolean).flatMap(line=>{
    const i=line.indexOf('\t'),[mode,type,oid]=line.slice(0,i).split(' '),path=line.slice(i+1);
    return type==='blob'&&path.endsWith('.lean')?[{path,oid}]:[];
   });cache.set(sha,files);
  }
  return {repo:cwd,ref,sha,files:cache.get(sha)};
 });
}
const snapshot=JSON.parse(readFileSync(new URL('./director_snapshot.json',import.meta.url),'utf8'));
const research=JSON.parse(readFileSync(new URL('./director_mathematics.json',import.meta.url),'utf8'));
function workload(catalog,scope){
 const common={evidence_policy:"Give actual derivation, exact statement, scope, assumptions, dependencies, candidate code, verification performed, and first unresolved step. No invented proofs or status changes.",research:"Explore new routes freely, no prior proof or external recognition required to begin."};
 const jobs=Object.entries(catalog.lanes).flatMap(([line,l])=>l.tasks.map(t=>({...t,line,target:l.target,areas:l.areas,state:"queued",...common})));
 const shared=catalog.cross_cutting.map(t=>({...t,line:"MCNF",state:"queued",...common}));
 const all=[...shared,...jobs];if(scope&&scope!=="all"&&!all.some(t=>t.line===scope))throw Error("unknown lane");
 return {identity:catalog.identity,scope:scope||"all",tasks:all.filter(t=>!scope||scope==="all"||t.line===scope),certificate_issued:false};
}
const [cmd,...args]=process.argv.slice(2);
const out=x=>console.log(JSON.stringify(x,null,2));
if(cmd==='terminal'){
 const r=execFileSync(process.execPath,[fileURLToPath(new URL('./terminal_agents.mjs',import.meta.url)),...args],{encoding:'utf8',maxBuffer:128*1024*1024});process.stdout.write(r);
}
else if(cmd==='arquiteto'){
 try{process.stdout.write(execFileSync('python3',[fileURLToPath(new URL('./arquiteto.py',import.meta.url)),...args],{encoding:'utf8',maxBuffer:128*1024*1024}));}
 catch(e){process.stdout.write(e.stdout||'');process.stderr.write(e.stderr||'');process.exitCode=e.status||1;}
}
else if(cmd==='fechamento'){
 try{process.stdout.write(execFileSync('python3',['-B',fileURLToPath(new URL('./composicao.py',import.meta.url)),...args],{encoding:'utf8',maxBuffer:512*1024*1024}));}
 catch(e){process.stdout.write(e.stdout||'');process.stderr.write(e.stderr||'');process.exitCode=e.status||1;}
}
else if(cmd==='obrigacao'){
 process.stdout.write(execFileSync('python3',['-B',fileURLToPath(new URL('./agentes_obrigacoes.py',import.meta.url)),...args],{encoding:'utf8',maxBuffer:128*1024*1024}));
}
else if(cmd==='final-root-plan')out(JSON.parse(readFileSync(new URL('./final_root_plan.json',import.meta.url),'utf8')));
else if(cmd==='root'){
 const r=execFileSync(process.execPath,[fileURLToPath(new URL('./root_agents.mjs',import.meta.url)),...args],{encoding:'utf8',maxBuffer:128*1024*1024});process.stdout.write(r);
}
else if(cmd==='team'){
 const r=execFileSync(process.execPath,[fileURLToPath(new URL('./director_team.mjs',import.meta.url)),...args],{encoding:'utf8',maxBuffer:128*1024*1024});process.stdout.write(r);
}
else if(cmd==='mathematics')out(research);
else if(cmd==='workload')out(workload(research,args[0]||'all'));
else if(cmd==='snapshot')out(snapshot);
else if(cmd==='delegate'){const l=snapshot.interventions.find(x=>x.line===args[0]);if(!l)throw Error('unknown lane');out(l);}
else if(cmd==='route'){const x=JSON.parse(readFileSync(args[0],'utf8'));out(plan(x.goal,x.routes,x.observed||[],x.budget??2000));}
else if(cmd==='scan'){
 if(!args.length)throw Error('specify base repository directory, then optional other repository directories');
 const all=args.flatMap(scan),h=git(args[0],['rev-parse','HEAD']).trim(),base=all.find(r=>r.repo===args[0]&&r.sha===h);
 if(!base)throw Error('HEAD not found in local refs');
 out({base:{repo:base.repo,sha:h},refs:all.map(({files,...r})=>({...r,lean_count:files.length})),comparison:compare(base,all.filter(r=>r.repo!==base.repo||r.sha!==base.sha)),scope:'locally available refs; read only, no fetch, merge, proof or certificate'});
}else throw Error('obrigacao [ID|expor] | arquiteto [REPO.git...] | fechamento REPO.git [REPO.git...] | terminal [SDX09|SDX10|SDX11] | root [all|SDX10|SDX11|SDX09] | team plan|probe|job|run | mathematics | workload [LINE|all] | snapshot | delegate LINE | route FILE | scan REPO [REPO...]');
