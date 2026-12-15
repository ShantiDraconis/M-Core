import {spawnSync} from 'node:child_process';
import {mkdirSync,writeFileSync,mkdtempSync} from 'node:fs';
import {join} from 'node:path';
const base='/data';mkdirSync(base,{recursive:true});const dir=mkdtempSync(join(base,'guided-'));
const run=(file,args)=>{const r=spawnSync(process.execPath,[file,...args],{encoding:'utf8',maxBuffer:128*1024*1024,stdio:['ignore','pipe','inherit']});if(r.status!==0)throw Error(r.stderr||String(r.error));return JSON.parse(r.stdout);};
const director='atk-kernel/mcnf/shanti_director.mjs';
const save=(name,data)=>writeFileSync(join(dir,name),JSON.stringify(data,null,2));
save('root-before.json',run(director,['root','all']));
save('analytical-summary.json',run('atk-kernel/mcnf/analytical_certificates.mjs',[join(dir,'analytical')]));
const plan=run(director,['team','plan']);save('dispatch.json',plan);
const count=plan.jobs.filter(j=>j.state==='queued').length;
if(count){
 const batch=run(director,['team','run','/app/atk-kernel/mcnf/math_worker.mjs',join(dir,'workers'),String(count)]);
 save('results.json',batch);
 const states={};for(const r of batch.results||[])states[r.state]=(states[r.state]||0)+1;
 console.log(JSON.stringify({event:'WORKER_BATCH_OUTCOME',states,deferred:batch.deferred,not_dispatched:batch.not_dispatched,terminal_certificate:false}));
}
save('root-after.json',run(director,['root','all']));
console.log(JSON.stringify({dir,dispatched:count,terminal_certificate:false}));
