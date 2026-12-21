#!/usr/bin/env node
import {readFileSync,writeFileSync,mkdirSync,existsSync,renameSync,openSync,fsyncSync,closeSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {spawnSync,spawn} from 'node:child_process';
import {resolve} from 'node:path';
// Evidências consolidadas pelo diretor (evidencias.py), entregues junto com cada pacote:
// linha -> obrigações -> lacuna, vetor V/F/C/N e as evidências mais fortes; tarefas transversais recebem o mapa das lacunas.
// Foco (MCORE_FOCO="B5,B6,B7"): peças prioritárias; as linhas que as contêm vão primeiro na fila e o pacote leva o foco.
const FOCO=(process.env.MCORE_FOCO||'').split(',').map(x=>x.trim()).filter(Boolean);
let LINHAS=null;
let TERMINAIS=null;
function terminalDo(job){
 if(TERMINAIS===null){try{TERMINAIS=JSON.parse(readFileSync(new URL('../scripts/direct_terminal_gates.json',import.meta.url),'utf8')).lines;}catch{TERMINAIS=[];}}
 return TERMINAIS.find(l=>l.id===job.line)||{mode:'select_exact_one_of_seven',lines:TERMINAIS};
}
function linhasDoRegistro(){
 if(LINHAS)return LINHAS;
 try{const t=JSON.parse(readFileSync(new URL('../scripts/terminal_gates.json',import.meta.url),'utf8'));
  LINHAS=Object.fromEntries(t.lines.map(l=>[l.id,[...(l.bridges||[]),...(l.obligations||[]),...(l.linking?[].concat(l.linking):[])]]));}catch{LINHAS={};}
 return LINHAS;
}
function focoDo(job){const p=linhasDoRegistro()[job.line]||[];const f=p.filter(x=>FOCO.includes(x));return f.length?f:null;}
function ordenarPorFoco(jobs){
 if(!FOCO.length)return jobs;
 const peso=j=>{const p=linhasDoRegistro()[j.line]||[];const k=FOCO.findIndex(x=>p.includes(x));return k<0?FOCO.length:k;};
 return jobs.map((j,i)=>[j,i]).sort((a,b)=>peso(a[0])-peso(b[0])||a[1]-b[1]).map(x=>x[0]);
}
let EVID=null;
function evidenciasDo(job){
 try{if(EVID===null)EVID=process.env.MCORE_EVIDENCIAS?JSON.parse(readFileSync(process.env.MCORE_EVIDENCIAS,'utf8')):false;}catch{EVID=false;}
 if(!EVID)return null;
 const resumo=(id,n)=>{const o=EVID.obrigacoes[id];if(!o)return {id,ausente:true};
  return {id,status:o.status,enunciado:o.enunciado,relatorio:o.relatorio,lacuna:o.lacuna,por_tipo:o.por_tipo,
   evidencias:o.evidencias.filter(e=>!e.externa).slice(0,n).map(e=>({repo:e.repo,caminho:e.caminho,tipo:e.tipo,trecho:e.trecho.slice(0,240)}))};};
 const pecas=EVID.por_linha?.[job.line];
 if(pecas){
  const alvo=new Set(pecas);
  const transversais=Object.entries(EVID.por_linha||{}).filter(([linha])=>linha!==job.line).map(([linha,ids])=>{
   const candidatos=ids.filter(id=>!alvo.has(id)&&EVID.obrigacoes[id]?.problema!==job.line)
    .flatMap(id=>{const o=EVID.obrigacoes[id];return (o?.evidencias||[]).filter(e=>!e.externa&&e.tipo==='cita_prova_kernel'&&e.axiomas_padrao===true).slice(0,1).map(e=>({id,linha,status:o.status,repo:e.repo,caminho:e.caminho,blob:e.blob,trecho:e.trecho.slice(0,240),estado:'PISTA_REQUER_VERIFICACAO'}));});
   return {linha,candidatos:candidatos.slice(0,2)};
  });
  return {linha:job.line,pecas:pecas.map(id=>resumo(id,8)),cirurgia_transversal:{versao:1,alvo:job.line,proibido_usar_alvo_como_premissa:true,outras_linhas:transversais,leis_universais:'registro/UNIVERSAL_FORMALISM_INDEX.json',nota:'Cada pista requer prova, independência e transporte; não constitui certificado.'}};
 }
 return {cirurgia_transversal:{versao:1,alvo:'selecionar uma linha antes de provar',proibido_usar_alvo_como_premissa:true,leis_universais:'registro/UNIVERSAL_FORMALISM_INDEX.json'},lacunas:Object.keys(EVID.obrigacoes).filter(id=>EVID.obrigacoes[id].lacuna).map(id=>resumo(id,2))};
}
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
function modularProbe(){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const pow=(a,n,m)=>{let r=1;while(n--){r=r*a%m;}return r;};
 const moduli=[4,8,9,16,25,27,7,13,19,31];let tested=0,unitExcluded=[],trivialWitness=0;
 for(let x=3;x<=12;x++)for(let y=x;y<=12;y++)for(let z=3;z<=12;z++){
  if(gcd(x,gcd(y,z))>2||(4<=gcd(x,y)&&z%2===0)||(3<=gcd(x,y)&&z%3===0)||(x%4===0&&y%2===0&&z%4===0)||(x%2===0&&y%4===0&&z%4===0))continue;
  tested++;
  for(const m of moduli){
   if((pow(1,x,m)+pow(0,y,m)-pow(1,z,m))%m!==0)throw Error("trivial witness");
   trivialWitness++;
   const units=Array.from({length:m},(_,i)=>i).filter(i=>gcd(i,m)===1);
   const c=new Set(units.map(i=>pow(i,z,m)));
   if(!units.some(a=>units.some(b=>c.has((pow(a,x,m)+pow(b,y,m))%m))))unitExcluded.push({exponents:[x,y,z],modulus:m,condition:"gcd(abc,m)=1"});
  }
 }
 return {tested,moduli,trivialWitness,unconditional_exclusions:0,conditional_unit_exclusions:unitExcluded,scope:"For a recorded triple and modulus, no solution with all bases units modulo m. Does not exclude solutions with one base divisible by a prime of m. Pairwise-coprime residue search always admits (1,0,1); no universal Beal conclusion."};
}
function deterministicProbe(registry,workload,snapshot,rec){
 const ids=new Set(registry.map(a=>a.id));const all=workload.tasks;
 if(ids.size!==registry.length||new Set(all.map(a=>a.id)).size!==all.length)throw Error("duplicate IDs");
 const modular=modularProbe();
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
 return {registry_count:ids.size,mission_count:all.length,stored_gap:lineChecks.reduce((s,l)=>s+l.gap,0),line_checks:lineChecks,Beal:modular,BSD:{curve:"y²=x³-x",counts,scope:"finite good-prime coefficients, not rank equality"},YM:{jacobi_basis_triples:jacobi,scope:"real Lie bracket on R³; does not establish genuine quantum Yang-Mills"},cross_branch:{new_content:snapshot.comparison.new_content.length,conflicts:snapshot.comparison.conflicts.length,scope:"prior five-tree comparison"},certificate_issued:false};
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
 const executable=args[0],directory=args[1],limit=Number(args[2]||'1'),offset=Number(args[3]||'0');
 if(!executable||!directory||!Number.isInteger(limit)||limit<1||limit>dispatch.jobs.length||!Number.isInteger(offset)||offset<0)throw Error('run EXECUTABLE OUTPUT_DIR MAX_JOBS [OFFSET]');
 const path=resolve(directory);mkdirSync(path,{recursive:true});
 const todos=ordenarPorFoco(dispatch.jobs.filter(j=>j.state==='queued')),results=[];
 // Delta: um pacote idêntico (mesma tarefa, mesmas evidências) não é reenviado se já passou no kernel ou se
 // esgotou MCORE_TENTATIVAS_MAX tentativas respondidas; falha de infraestrutura (worker_failed) não conta.
 const memPath=process.env.MCORE_AGENTES_MEMORIA||'';
 let memoria={};if(memPath&&existsSync(memPath))memoria=JSON.parse(readFileSync(memPath,'utf8'));
 const maxTent=Math.max(1,Number(process.env.MCORE_TENTATIVAS_MAX)||2);
 const base=job=>({id:job.id,task_ids:job.task_ids,tasks:work.tasks.filter(t=>job.task_ids.includes(t.id)),evidencias:evidenciasDo(job),foco:focoDo(job),terminal_target:terminalDo(job),route:'DIRECT_TERMINAL_V1'});
 const hashDe=job=>createHash('sha256').update(JSON.stringify(base(job))).digest('hex').slice(0,16);
 const esgotado=job=>{const m=memoria[job.id]?.[hashDe(job)];return !!m&&(m.ultimo==='KERNEL_OK'||m.tentativas>=maxTent);};
 // Agente C (reconstrução independente): para cada pacote que passou no kernel, uma tarefa "C-<id>" com o mesmo
 // enunciado, sem a prova de A, por outro provedor. Entra na frente da fila: confirma antes de avançar.
 const okDe=id=>Object.values(memoria[id]||{}).find(m=>m.ultimo==='KERNEL_OK');
 const reconstrucoes=dispatch.jobs.filter(j=>!String(j.id).startsWith('C-')&&okDe(j.id))
  .map(j=>({...j,id:'C-'+j.id,base_id:j.id,papel:'reconstrucao_independente',evitar_provedor:okDe(j.id).provedor||null}));
 const eligible=[...reconstrucoes,...todos].filter(j=>!esgotado(j));
 const delta={na_fila:todos.length,ja_resolvidos_ou_esgotados:todos.length+reconstrucoes.length-eligible.length,elegiveis:eligible.length,
  reconstrucoes_C:{pendentes:reconstrucoes.filter(j=>!esgotado(j)).length,confirmadas:reconstrucoes.filter(j=>okDe(j.id)).length}};
 // OFFSET faz a fila girar entre ciclos: cada ciclo pega os próximos MAX_JOBS pacotes.
 // Até metade das vagas vai para reconstruções C (prioridade); o resto gira sobre a fila normal pelo OFFSET.
 const cElig=eligible.filter(j=>j.papel==='reconstrucao_independente'),aElig=eligible.filter(j=>j.papel!=='reconstrucao_independente');
 const cVagas=Math.min(cElig.length,Math.ceil(limit/2)),aVagas=Math.min(aElig.length,limit-cVagas);
 const queue=[...cElig.slice(0,cVagas),...Array.from({length:aVagas},(_,k)=>aElig[(offset+k)%aElig.length])];let cursor=0;
 const concurrency=Math.max(1,Math.min(4,Number(process.env.MCORE_WORKERS)||2));
 async function runOne(job){
  const h=hashDe(job);
  if(existsSync(resolve(path,job.id+'.json')))throw Error('checkpoint existente; use um novo ciclo: '+job.id);
  // Tentativas anteriores (de qualquer versão do pacote) vão junto: a IA não repete o caminho que já falhou.
  const anteriores=Object.values(memoria[job.id]||{}).flatMap(m=>m.motivos||[]).slice(-5);
  const packet={...job,ordem:eligible.indexOf(job),tasks:work.tasks.filter(t=>job.task_ids.includes(t.id)),evidencias:evidenciasDo(job),foco:focoDo(job),terminal_target:terminalDo(job),route:'DIRECT_TERMINAL_V1',
   tentativas_anteriores:anteriores,packet_hash:h};
  const r=await new Promise(resolveResult=>{
   const child=spawn(executable,[],{shell:false});let stdout='',stderr='',error=null;
   const timer=setTimeout(()=>{error='timeout';child.kill('SIGKILL');},Math.max(10000,Number(process.env.MCORE_JOB_TIMEOUT_MS)||120000));
   child.stdout.on('data',d=>{stdout+=d;if(stdout.length>4*1024*1024){error='output limit';child.kill('SIGKILL');}});
   child.stderr.on('data',d=>{stderr+=d;if(stderr.length>4*1024*1024){error='output limit';child.kill('SIGKILL');}});
   child.on('error',e=>{error=e.message;});child.stdin.on('error',e=>{error=e.message;});
   child.on('close',(status,signal)=>{clearTimeout(timer);resolveResult({status,signal,stdout,stderr,error});});
   child.stdin.end(JSON.stringify(packet));
  });
  let returned=null;try{returned=JSON.parse(r.stdout);}catch{}
  const result={id:job.id,exit:r.status,error:r.error,signal:r.signal,stdout:r.stdout,stderr:r.stderr,returned,state:r.status===0&&returned!==null&&!r.error?'worker_returned_unverified':'worker_failed',packet_hash:h,certificate_issued:false};
  const dest=resolve(path,job.id+'.json'),tmp=dest+'.tmp';
  const fd=openSync(tmp,'wx');
  try{writeFileSync(fd,JSON.stringify(result,null,2));fsyncSync(fd);}finally{closeSync(fd);}
  renameSync(tmp,dest);
  const dfd=openSync(path,'r');try{fsyncSync(dfd);}finally{closeSync(dfd);}
  results.push({id:job.id,state:result.state});
  console.error(JSON.stringify({worker:job.id,state:result.state,completed:results.length,total:queue.length}));
 }
 await Promise.all(Array.from({length:concurrency},async()=>{while(cursor<queue.length){const job=queue[cursor++];await runOne(job);}}));
 out({results,delta,not_dispatched:eligible.length-results.length,deferred:dispatch.jobs.length-todos.length,certificate_issued:false});
}else throw Error('plan | probe | job ID | run EXECUTABLE OUTPUT_DIR MAX_JOBS [OFFSET]');
