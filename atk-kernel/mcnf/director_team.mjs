#!/usr/bin/env node
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {resolve} from 'node:path';
function buildDispatch(roles,workload,source){
 const ids=new Set();const tasks=workload.tasks,lanes=["RH","Beal","NS","PNP","Hodge","BSD","YM"];
 const jobs=roles.map(a=>{
  if(ids.has(a.id))throw Error("duplicate agent "+a.id);ids.add(a.id);
  const n=Number(a.id.slice(1));let line=null;
  if(/^A0[1-7]$/.test(a.id))line=lanes[n-1];
  else if(/^A\d+$/.test(a.id)&&n>=43&&n<=70)line=lanes[Math.floor((n-43)/4)];
  else {const m=a.nome.match(/^(RH|Beal|NS|PNP|Hodge|BSD|YM):/);if(m)line=m[1];}
  const outside=a.status==="adiado_fora_de_escopo";
  const associated=outside?[]:line?tasks.filter(t=>t.line===line):tasks;
  return {id:a.id,role:a.nome,mission:a.mission||a.nome,capabilities:a.features||[],target:a.target||null,deliverable:a.output||null,previous_status:a.status,source,line:line||"cross-cutting",task_ids:associated.map(t=>t.id),mode:outside?"out_of_scope":"worker_required",state:outside?"deferred":"queued",contract:"Provide actual evidence, exact proposition, proof or first unresolved inference, dependencies, artifact and verification scope. Do not set terminal flags."};
 });
 return {source,jobs,scope:"role registry and dispatch packets; overlapping role IDs are not independent processes",certificate_issued:false};
}
function deterministicProbe(registry,workload,snapshot,rec){
 const ids=new Set(registry.map(a=>a.id));const all=workload.tasks;
 if(ids.size!==registry.length||new Set(all.map(a=>a.id)).size!==all.length)throw Error("duplicate IDs");
 const gcd=(a,b)=>b===0?a:gcd(b,a%b);
 const modpow=(a,n,m)=>{let x=1;for(let k=0;k<n;k++)x=x*a%m;return x;};
 const beal=[];let tested=0;
 for(let x=3;x<=12;x++)for(let y=x;y<=12;y++)for(let z=3;z<=12;z++){
  if(gcd(x,gcd(y,z))>2)continue;
  if((x%4===0&&y%4===0&&z%2===0)||(x%4===0&&y%2===0&&z%4===0)||(x%2===0&&y%4===0&&z%4===0)||(gcd(x,y)>=4&&z%2===0)||(gcd(x,y)>=3&&z%3===0))continue;
  tested++;
  for(const m of [4,8,9,16,25,27,7,13,19,31]){
   let possible=false;
   const pow=Array.from({length:m},(_,i)=>[modpow(i,x,m),modpow(i,y,m),modpow(i,z,m)]);
   const primes=[2,3,5,7,11,13,17,19,23,29,31].filter(p=>m%p===0);
   outer:for(let a=0;a<m;a++)for(let b=0;b<m;b++)for(let c=0;c<m;c++){
    if(primes.some(p=>[a,b,c].filter(t=>t%p===0).length>=2))continue;
    if((pow[a][0]+pow[b][1]-pow[c][2])%m===0){possible=true;break outer;}
   }
   if(!possible){beal.push({exponents:[x,y,z],modulus:m});break;}
  }
 }
 // Exact point counts for E:y²=x³-x at good odd primes.
 const counts=[3,5,7,11,13,17,19,23,29,31].map(p=>{
  let points=1;for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(((y*y-(x*x*x-x))%p+p)%p===0)points++;
  const ap=p+1-points;if(ap*ap>4*p)throw Error("Hasse check");
  return {p,points,ap};
 });
 // finite exact certificate of Jacobi for su(2) structure constants on basis
 const eps=(i,j,k)=>i===j||i===k||j===k?0:((i-j)*(j-k)*(k-i)>0?1:-1);
 const basis=i=>Array.from({length:3},(_,j)=>i===j?1:0);
 const bracket=(a,b)=>[0,1,2].map(k=>a.reduce((s,x,i)=>s+b.reduce((t,y,j)=>t+x*y*eps(i,j,k),0),0));
 let jacobi=0;for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++){
  const a=basis(i),b=basis(j),c=basis(k);const u=bracket(a,bracket(b,c)),v=bracket(b,bracket(c,a)),w=bracket(c,bracket(a,b));if(u.some((x,l)=>x+v[l]+w[l]!==0))throw Error("Jacobi");jacobi++;
 }
 // Candidate inspection and workload alignment, not proving modelGenuino.
 const lineChecks=rec.linhas.map(l=>({line:l.id,gap:Object.values(l.vetor_proved).reduce((s,v)=>s+2-v,0),recorded:l.distancia_proved,missing:Object.keys(l.vetor_proved).filter(k=>l.vetor_proved[k]!==2),model_or_fidelity_open:l.vetor_proved.ligacaoFechada!==2||l.vetor_proved.fidelidadeSemantica!==2}));
 if(lineChecks.some(l=>l.gap!==l.recorded))throw Error("inconsistent stored gap");
 return {registry_count:ids.size,mission_count:all.length,stored_gap:lineChecks.reduce((s,l)=>s+l.gap,0),line_checks:lineChecks,Beal:{tested_exponent_triples:tested,range:"3..12, x<=y, residual final",moduli:[4,8,9,16,25,27,7,13,19,31],excluded:beal,scope:"fixed exponent triples only; for a listed modulus all residue triples compatible with pairwise coprimality were exhausted; not universal Beal"},BSD:{curve:"y²=x³-x",counts,scope:"finite good-prime coefficients, not rank equality"},YM:{jacobi_basis_triples:jacobi,scope:"real Lie bracket on R³; does not establish genuine quantum Yang-Mills"},cross_branch:{new_content:snapshot.comparison.new_content.length,conflicts:snapshot.comparison.conflicts.length,scope:"prior five-tree comparison"},certificate_issued:false};
}
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
const reg=read('./director_team.json'),work=read('./director_workload.json'),snap=read('./director_snapshot.json'),rec=read('./registro_calculado.json');
const dispatch=buildDispatch(reg.roles,work,reg.source);
const [cmd,...args]=process.argv.slice(2);
const out=x=>console.log(JSON.stringify(x,null,2));
if(cmd==='plan')out(dispatch);
else if(cmd==='probe')out(deterministicProbe(reg.roles,work,snap,rec));
else if(cmd==='job'){
 const job=dispatch.jobs.find(j=>j.id===args[0]);if(!job)throw Error('unknown role');out({...job,tasks:work.tasks.filter(t=>job.task_ids.includes(t.id))});
}else if(cmd==='run'){
 // Explicit opt-in worker command. No shell; a worker reads JSON from stdin and writes JSON stdout.
 // No automatic promotion or interpretation of returned claims. Use an isolated worker environment.
 const executable=args[0],directory=args[1],limit=Number(args[2]||'1');
 if(!executable||!directory||!Number.isInteger(limit)||limit<1||limit>dispatch.jobs.length)throw Error('run EXECUTABLE OUTPUT_DIR MAX_JOBS');
 const path=resolve(directory);mkdirSync(path,{recursive:true});
 const eligible=dispatch.jobs.filter(j=>j.state==='queued'),results=[];
 for(const job of eligible.slice(0,limit)){
  const packet={...job,tasks:work.tasks.filter(t=>job.task_ids.includes(t.id))};
  const r=spawnSync(executable,[],{input:JSON.stringify(packet),encoding:'utf8',timeout:120000,maxBuffer:4*1024*1024,shell:false});
  let returned=null;try{returned=JSON.parse(r.stdout||'');}catch{}
  const result={id:job.id,exit:r.status,error:r.error?.message||null,signal:r.signal,stdout:r.stdout,stderr:r.stderr,returned,state:r.status===0&&returned!==null?'worker_returned_unverified':'worker_failed',certificate_issued:false};
  writeFileSync(resolve(path,job.id+'.json'),JSON.stringify(result,null,2),{flag:'wx'});results.push({id:job.id,state:result.state});
 }
 out({results,not_dispatched:eligible.length-results.length,deferred:dispatch.jobs.length-eligible.length,certificate_issued:false});
}else throw Error('plan | probe | job ID | run EXECUTABLE OUTPUT_DIR MAX_JOBS');
