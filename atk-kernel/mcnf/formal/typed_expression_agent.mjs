import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {spawnSync} from 'node:child_process';
const dir='/data/formal/cognitive',out=dir+'/typed-probes';mkdirSync(out,{recursive:true});
const rows=JSON.parse(readFileSync(dir+'/uire-classified.json','utf8')).filter(r=>r.classification==='TYPED_EXPRESSION_REQUIRES_ELABORATION');
const groups=new Map();for(const r of rows){if(!groups.has(r.path))groups.set(r.path,[]);groups.get(r.path).push(r)}
const failures=[];let attempted=0,compiled=0;for(const [path,items] of groups){const cwd=path.startsWith('atk-kernel/')?'/app/atk-kernel':'/app';const target='/app/'+path;const r=spawnSync('lake',['env','lean',target],{cwd,encoding:'utf8',timeout:90000,maxBuffer:2097152});attempted+=items.length;if(r.status===0)compiled+=items.length;else failures.push({path,cwd,count:items.length,exit:r.status,diagnostic:((r.stdout||'')+'\n'+(r.stderr||'')).slice(0,700),spawnError:r.error?.code||null});writeFileSync(out+'/'+items[0].index+'.json',JSON.stringify({path,indices:items.map(x=>x.index),exit:r.status,diagnostics:(r.stdout||'')+'\n'+(r.stderr||''),typeExtracted:false,resolved:false}));}
console.log(JSON.stringify({event:'A54_TYPED_EXPRESSION_PROBE',total:rows.length,attempted,compiled,typeExtracted:0,terminal_certificate:false}));

writeFileSync(out+'/failure-summary.json',JSON.stringify(failures,null,2));for(const failure of failures)console.log(JSON.stringify({event:'A54_COMPILE_BLOCKER',...failure}));
