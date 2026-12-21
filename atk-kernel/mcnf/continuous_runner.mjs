import {mkdirSync,writeFileSync,renameSync,existsSync,readFileSync,readdirSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {join} from 'node:path';
// Ciclo contínuo do diretor com executores de IA.
// Cada ciclo: monta o plano, entrega os próximos MCORE_MAX_JOBS pacotes ao executor (MCORE_WORKER),
// e, com MCORE_VERIFY=1, passa todo código Lean devolvido pelo kernel (verificar_lean.mjs).
// Teto de gasto: MCORE_MAX_JOBS pacotes por ciclo, um ciclo a cada MCORE_CYCLE_SECONDS,
// e no máximo MCORE_MAX_CYCLES ciclos (0 = sem limite). Nenhum resultado vira certificado.
const dir=process.env.MCORE_STATE_DIR||'/data';
mkdirSync(dir,{recursive:true});
const run=(args)=>{const r=spawnSync(process.execPath,['atk-kernel/mcnf/shanti_director.mjs',...args],{encoding:'utf8',maxBuffer:128*1024*1024});if(r.status!==0)throw Error(r.stderr||String(r.error));return JSON.parse(r.stdout);};
const save=(name,obj)=>{const p=join(dir,name);writeFileSync(p+'.tmp',JSON.stringify(obj,null,2));renameSync(p+'.tmp',p);};
const num=(v,d)=>{const n=Number(v);return Number.isFinite(n)?n:d;};
const maxJobs=Math.max(1,Math.floor(num(process.env.MCORE_MAX_JOBS,5)));
const cycleSeconds=Math.max(60,num(process.env.MCORE_CYCLE_SECONDS,21600));
const maxCycles=Math.max(0,Math.floor(num(process.env.MCORE_MAX_CYCLES,0)));
const verify=process.env.MCORE_VERIFY==='1';
// Memória do delta: por tarefa e por hash do pacote, quantas tentativas respondidas e o último estado no kernel.
const memPath=join(dir,'agentes_memoria.json');process.env.MCORE_AGENTES_MEMORIA=memPath;
function atualizarMemoria(output,verificacao){
 let mem={};try{if(existsSync(memPath))mem=JSON.parse(readFileSync(memPath,'utf8'));}catch{mem={};}
 const porJob=Object.fromEntries(((verificacao&&verificacao.resultados)||[]).map(r=>[r.job,r]));
 for(const f of readdirSync(output).filter(f=>f.endsWith('.json')&&f!=='verificacao.json')){
  let r;try{r=JSON.parse(readFileSync(join(output,f),'utf8'));}catch{continue;}
  if(!r.id||!r.packet_hash||r.state!=='worker_returned_unverified')continue;  // falha de infraestrutura não conta
  const v=porJob[r.id]||{};const e=((mem[r.id]=mem[r.id]||{})[r.packet_hash]=mem[r.id][r.packet_hash]||{tentativas:0,motivos:[]});
  e.tentativas++;e.ultimo=v.estado||'SEM_VERIFICACAO';e.quando=new Date().toISOString();
  if(v.estado&&v.estado!=='KERNEL_OK')e.motivos=[...e.motivos,`${v.estado}: ${(v.motivo||'').slice(0,300)}`].slice(-5);
 }
 save('agentes_memoria.json',mem);
}
let cycle=0;const state=join(dir,'runtime.json');if(existsSync(state))cycle=JSON.parse(readFileSync(state,'utf8')).cycle||0;
const worker=process.env.MCORE_WORKER;
const startCycle=cycle;
while(true){
 try{
 const plan=run(['team','plan']),work=run(['workload','all']),root=run(['root','all']);
 save('dispatch.json',plan);save('workload.json',work);save('root.json',root);
 const eligible=plan.jobs.filter(j=>j.state==='queued');
 if(!worker){save('runtime.json',{cycle,status:'BLOCKED_NO_MATHEMATICAL_WORKER',queued:eligible.length,certificate_issued:false});console.error('BLOCKED_NO_MATHEMATICAL_WORKER');process.exit(78);}
 if(!eligible.length){save('runtime.json',{cycle,status:'NO_QUEUED_JOBS',certificate_issued:false});console.log('NO_QUEUED_JOBS');process.exit(0);}
 cycle++;const output=join(dir,'cycle-'+cycle);mkdirSync(output,{recursive:true});
 const n=Math.min(maxJobs,eligible.length),offset=((cycle-1)*maxJobs)%eligible.length;
 const result=run(['team','run',worker,output,String(n),String(offset)]);
 let verificacao=null;
 if(verify){
  const v=spawnSync(process.execPath,['atk-kernel/mcnf/verificar_lean.mjs',output],{encoding:'utf8',maxBuffer:64*1024*1024});
  try{verificacao=JSON.parse(v.stdout.trim().split('\n').pop());}catch{verificacao={erro:(v.stderr||String(v.error)).slice(0,2000)};}
  try{verificacao=JSON.parse(readFileSync(join(output,'verificacao.json'),'utf8'));}catch{}
 }
 atualizarMemoria(output,verificacao);
 const status=verify?'WORKER_RESULTS_KERNEL_CHECKED':'WORKER_RESULTS_UNVERIFIED';
 save('runtime.json',{cycle,status,jobs:n,offset,queued:eligible.length,result,verificacao,certificate_issued:false});
 console.log('SHANTI_AGENTES_CICLO '+JSON.stringify({cycle,status,jobs:n,offset,queued:eligible.length,
  estados:result.results.reduce((a,r)=>(a[r.state]=(a[r.state]||0)+1,a),{}),delta:result.delta,verificacao:verificacao&&(verificacao.resumo||verificacao)}));
 }catch(e){save('runtime.json',{cycle,status:'ERROR',error:String(e),certificate_issued:false});console.error(e);process.exit(1);}
 // No saved root flag is accepted as proof. KERNEL_OK only means a local kernel compile.
 if(maxCycles&&cycle-startCycle>=maxCycles){console.log('SHANTI_AGENTES_FIM '+JSON.stringify({ciclos:cycle-startCycle}));process.exit(0);}
 await new Promise(r=>setTimeout(r,cycleSeconds*1000));
}
