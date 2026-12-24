import {mkdirSync,writeFileSync,renameSync,existsSync,readFileSync,readdirSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {join} from 'node:path';
import {lerTrava, destravarSePedido, impressao, prevooOk, gastoTotal, orcamento} from './travas_custo.mjs';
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
// Teto global (persistente): nenhum ciclo de número maior que MCORE_CICLO_FINAL começa (0 = sem teto).
const cicloFinal=Math.max(0,Math.floor(num(process.env.MCORE_CICLO_FINAL,0)));
const verify=process.env.MCORE_VERIFY==='1';
// Memória do delta: por tarefa e por hash do pacote, quantas tentativas respondidas e o último estado no kernel.
const memPath=join(dir,'agentes_memoria.json');process.env.MCORE_AGENTES_MEMORIA=memPath;
function atualizarMemoria(output,verificacao,ciclo){
 let mem={};if(existsSync(memPath))mem=JSON.parse(readFileSync(memPath,'utf8')); // falha fechada: nunca sobrescreve memória corrompida
 const porJob=Object.fromEntries(((verificacao&&verificacao.resultados)||[]).map(r=>[r.job,r]));
 for(const f of readdirSync(output).filter(f=>f.endsWith('.json')&&f!=='verificacao.json')){
  let r;try{r=JSON.parse(readFileSync(join(output,f),'utf8'));}catch{continue;}
  if(!r.id||!r.packet_hash||r.state!=='worker_returned_unverified')continue;  // falha de infraestrutura não conta
  const v=porJob[r.id]||{};const e=((mem[r.id]=mem[r.id]||{})[r.packet_hash]=mem[r.id][r.packet_hash]||{tentativas:0,motivos:[]});
  if ((e.ultimo_ciclo||0) >= ciclo) continue; // replay idempotente
  e.ultimo_ciclo=ciclo;e.tentativas++;e.ultimo=v.estado||'SEM_VERIFICACAO';e.quando=new Date().toISOString();
  e.provedor=r.returned?.executor?.provider||e.provedor;if(r.returned?.executor?.independencia)e.independencia=r.returned.executor.independencia;
  if(v.estado&&v.estado!=='KERNEL_OK')e.motivos=[...e.motivos,`${v.estado}: ${(v.motivo||'').slice(0,300)}`].slice(-5);
 }
 save('agentes_memoria.json',mem);
}
function verificar(output){
 if(!verify)return null;
 const v=spawnSync(process.execPath,['atk-kernel/mcnf/verificar_lean.mjs',output],{encoding:'utf8',maxBuffer:64*1024*1024});
 if(v.status!==0)throw Error('verificador indisponivel: '+(v.stderr||String(v.error)).slice(0,1000));
 const resultado=JSON.parse(readFileSync(join(output,'verificacao.json'),'utf8'));
 if(!Array.isArray(resultado.resultados))throw Error('verificacao incompleta');
 return resultado;
}
let cycle=0;const state=join(dir,'runtime.json');
const anterior=existsSync(state)?JSON.parse(readFileSync(state,'utf8')):{};
cycle=anterior.cycle||0;
// Recupera ciclos abandonados (inclusive de versões antigas) sem reenviar respostas já gravadas.
// Novos ciclos nunca reutilizam diretórios existentes. Um worker interrompido antes de gravar pode ser reenviado.
const pendentes=readdirSync(dir,{withFileTypes:true})
 .filter(e=>e.isDirectory()&&/^cycle-\d+$/.test(e.name)).map(e=>Number(e.name.slice(6))).sort((a,b)=>a-b);
const finalizado=!['IN_PROGRESS','ERROR','RECOVERY_IN_PROGRESS'].includes(anterior.status);
for(const c of pendentes.filter(n=>n>cycle||(!finalizado&&n===cycle))){
 const output=join(dir,'cycle-'+c);
 save('runtime.json',{cycle:c,status:'RECOVERY_IN_PROGRESS',certificate_issued:false});
 const verificacao=verificar(output);
 atualizarMemoria(output,verificacao,c);
 cycle=c;
 save('runtime.json',{cycle,status:'CYCLE_RECOVERED',verificacao,certificate_issued:false});
 console.log('SHANTI_CICLO_RECUPERADO '+JSON.stringify({cycle,verificacao:verificacao?.resumo||null}));
}
cycle=Math.max(cycle,...pendentes,0);
const worker=process.env.MCORE_WORKER;
const startCycle=cycle;
while(true){
 try{
 const plan=run(['team','plan']),work=run(['workload','all']),root=run(['root','all']);
 save('dispatch.json',plan);save('workload.json',work);save('root.json',root);
 const eligible=plan.jobs.filter(j=>j.state==='queued');
 if(!worker){save('runtime.json',{cycle,status:'BLOCKED_NO_MATHEMATICAL_WORKER',queued:eligible.length,certificate_issued:false});console.error('BLOCKED_NO_MATHEMATICAL_WORKER');process.exit(78);}
 if(!eligible.length){save('runtime.json',{cycle,status:'NO_QUEUED_JOBS',certificate_issued:false});console.log('NO_QUEUED_JOBS');process.exit(0);}
 // Travas de custo: liberação manual explícita; com trava ativa, nenhum pacote sai.
 const liberada=destravarSePedido();if(liberada)console.log('SHANTI_AGENTES_DESTRAVADO '+JSON.stringify({id:liberada.id,motivo:liberada.motivo}));
 const trava=lerTrava();
 if(trava){save('runtime.json',{cycle,status:'TRAVADO',trava,certificate_issued:false});console.log('SHANTI_AGENTES_TRAVADO '+JSON.stringify(trava));process.exit(0);}
 if(cicloFinal&&cycle>=cicloFinal){save('runtime.json',{cycle,status:'TETO_ATINGIDO',ciclo_final:cicloFinal,certificate_issued:false});console.log('SHANTI_AGENTES_TETO '+JSON.stringify({ciclo:cycle,final:cicloFinal}));process.exit(0);}
 cycle++;const output=join(dir,'cycle-'+cycle);mkdirSync(output,{recursive:true});
 // Pré-voo: depois de trocar chave, modelo, provedores ou executor (ou de destravar), o ciclo leva só 1 pacote.
 const prevoo=!!worker&&!prevooOk(impressao(worker));
 const n=Math.min(prevoo?1:maxJobs,eligible.length),offset=((cycle-1)*maxJobs)%eligible.length;
 if(prevoo)console.log('SHANTI_AGENTES_PREVOO '+JSON.stringify({cycle:cycle,pacotes:n,gasto_usd:+gastoTotal().toFixed(4),orcamento_usd:orcamento()}));
 save('runtime.json',{cycle,status:'IN_PROGRESS',jobs:n,offset,queued:eligible.length,certificate_issued:false});
 const result=run(['team','run',worker,output,String(n),String(offset)]);
 const verificacao=verificar(output);
 atualizarMemoria(output,verificacao,cycle);
 const status=verify?'WORKER_RESULTS_KERNEL_CHECKED':'WORKER_RESULTS_UNVERIFIED';
 save('runtime.json',{cycle,status,jobs:n,offset,queued:eligible.length,result,verificacao,certificate_issued:false});
 // Motivo de cada worker_failed no log (sem segredos): fim do stderr do executor, com chaves mascaradas.
 const mascara=t=>String(t||'').replace(/sk-ant-[A-Za-z0-9_-]+/g,'sk-ant-***').replace(/(x-api-key|authorization|bearer)\s*[:=]?\s*\S+/gi,'$1 ***');
 for(const r of result.results.filter(r=>r.state==='worker_failed'))
  console.log('SHANTI_AGENTES_FALHA '+JSON.stringify({cycle,job:r.id,exit:r.exit,signal:r.signal||null,error:r.error||null,stderr:mascara(r.stderr).trim().split('\n').slice(0,3).join(' | ').slice(0,600)}));
 console.log('SHANTI_AGENTES_CICLO '+JSON.stringify({cycle,status,jobs:n,offset,queued:eligible.length,
  estados:result.results.reduce((a,r)=>(a[r.state]=(a[r.state]||0)+1,a),{}),delta:result.delta,verificacao:verificacao&&(verificacao.resumo||verificacao)}));
 }catch(e){save('runtime.json',{cycle,status:'ERROR',error:String(e),certificate_issued:false});console.error(e);process.exit(1);}
 // No saved root flag is accepted as proof. KERNEL_OK only means a local kernel compile.
 if(maxCycles&&cycle-startCycle>=maxCycles){console.log('SHANTI_AGENTES_FIM '+JSON.stringify({ciclos:cycle-startCycle}));process.exit(0);}
 await new Promise(r=>setTimeout(r,cycleSeconds*1000));
}
