import fs from 'node:fs';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
const base='/data/formal/a30';fs.mkdirSync(base,{recursive:true});
const mode=process.argv[2]||'preflight';
function audit(){
 const checks=[];
 const add=(id,ok,detail)=>checks.push({id,ok,detail});
 for(const f of ['lean-toolchain','lakefile.lean','atk-kernel/mcnf/formal/lean_inventory.json','atk-kernel/mcnf/formal/build_library.sh'])add('source:'+f,fs.existsSync(f),f);
 for(const f of ['verify.sh','build_library.sh']){const r=spawnSync('sh',['-n','atk-kernel/mcnf/formal/'+f]);add('syntax:'+f,r.status===0,String(r.stderr||''));}
 for(const f of fs.readdirSync('atk-kernel/mcnf/formal').filter(x=>x.endsWith('.mjs'))){if(f==='a30.mjs')continue;const r=spawnSync(process.execPath,['--check','atk-kernel/mcnf/formal/'+f]);add('syntax:'+f,r.status===0,String(r.stderr||''));}
 for(const cmd of ['lean','lake','git']){const r=spawnSync(cmd,['--version'],{timeout:15000});add('tool:'+cmd,r.status===0,String(r.stdout||r.stderr||r.error||''));}
 const probe=path.join(base,'.probe');try{fs.writeFileSync(probe,'ok');fs.unlinkSync(probe);add('persistence',true,'writable');}catch(e){add('persistence',false,String(e));}
 const report={time:new Date().toISOString(),mode,checks,passed:checks.every(x=>x.ok),certificate:false};
 const tmp=path.join(base,'report-'+process.pid+'.tmp');fs.writeFileSync(tmp,JSON.stringify(report,null,2));fs.renameSync(tmp,path.join(base,mode+'.json'));console.log(JSON.stringify({agent:'A30',mode,passed:report.passed,failed:checks.filter(x=>!x.ok).map(x=>x.id)}));return report.passed;
}
if(mode==='preflight'){if(!audit())process.exitCode=1;}else{audit();setInterval(audit,60000);}
