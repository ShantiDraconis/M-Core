import {mkdirSync,writeFileSync,renameSync,existsSync,readFileSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
import {join} from 'node:path';
const dir=process.env.MCORE_STATE_DIR||'/data';
mkdirSync(dir,{recursive:true});
const run=(args)=>{const r=spawnSync(process.execPath,['atk-kernel/mcnf/shanti_director.mjs',...args],{encoding:'utf8',maxBuffer:128*1024*1024});if(r.status!==0)throw Error(r.stderr||String(r.error));return JSON.parse(r.stdout);};
const save=(name,obj)=>{const p=join(dir,name);writeFileSync(p+'.tmp',JSON.stringify(obj,null,2));renameSync(p+'.tmp',p);};
let cycle=0;const state=join(dir,'runtime.json');if(existsSync(state))cycle=JSON.parse(readFileSync(state,'utf8')).cycle||0;
const worker=process.env.MCORE_WORKER;
while(true){
 try{
 const plan=run(['team','plan']),work=run(['workload','all']),root=run(['root','all']);
 save('dispatch.json',plan);save('workload.json',work);save('root.json',root);
 const eligible=plan.jobs.filter(j=>j.state==='queued');
 if(!worker){save('runtime.json',{cycle,status:'BLOCKED_NO_MATHEMATICAL_WORKER',queued:eligible.length,certificate_issued:false});console.error('BLOCKED_NO_MATHEMATICAL_WORKER');process.exit(78);}
 cycle++;const output=join(dir,'cycle-'+cycle);mkdirSync(output,{recursive:true});
 const result=run(['team','run',worker,output,String(eligible.length)]);
 save('runtime.json',{cycle,status:'WORKER_RESULTS_UNVERIFIED',result,certificate_issued:false});
 console.log(JSON.stringify({cycle,status:'WORKER_RESULTS_UNVERIFIED'}));
 }catch(e){save('runtime.json',{cycle,status:'ERROR',error:String(e),certificate_issued:false});console.error(e);process.exit(1);}
 // No saved root flag is accepted as proof. An independent verifier must be integrated.
 await new Promise(r=>setTimeout(r,1000));
}
