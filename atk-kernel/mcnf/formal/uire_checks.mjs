import {readFileSync,writeFileSync,mkdirSync,existsSync,renameSync} from 'node:fs';
import {spawn} from 'node:child_process';
import {createHash} from 'node:crypto';
const dir='/data/formal/cognitive/uire-checks';mkdirSync(dir,{recursive:true});
const rows=JSON.parse(readFileSync('/data/formal/cognitive/uire-index.json','utf8'));
const files=[...new Set(rows.filter(r=>!r.quarantined&&r.path.startsWith('lean/MCore/')).map(r=>r.path))];
const key=createHash('sha256').update(readFileSync('/app/lean-toolchain')).update(readFileSync('/app/lake-manifest.json')).update(process.env.MCORE_SOURCE_SHA||'unversioned').digest('hex');
let next=0,passed=0,failed=0;
async function worker(){while(next<files.length){const path=files[next++];const id=createHash('sha256').update(key).update(path).update(readFileSync('/app/'+path)).digest('hex');const dest=dir+'/'+id+'.json';const r=await new Promise(resolve=>{const child=spawn('lake',['env','lean',path],{cwd:'/app',env:{...process.env,LEAN_NUM_THREADS:'1'}});let log='';let timeout=false;const timer=setTimeout(()=>{timeout=true;child.kill('SIGKILL')},90000);for(const s of [child.stdout,child.stderr])s.on('data',d=>{log=(log+d).slice(-131072)});child.on('error',e=>{clearTimeout(timer);resolve({exit:-1,log:String(e),timeout})});child.on('close',exit=>{clearTimeout(timer);resolve({exit,log,timeout})});});const ok=r.exit===0&&!/sorry|admit|error:|warning:/i.test(r.log);const record={path,...r,compilePassed:ok,terminal_certificate:false};writeFileSync(dest+'.tmp',JSON.stringify(record));renameSync(dest+'.tmp',dest);if(ok)passed++;else failed++;console.log(JSON.stringify({event:'A53_UIRE_FILE_CHECK',path,passed:ok,timeout:r.timeout}));}}
await Promise.all([worker(),worker(),worker()]);console.log(JSON.stringify({event:'A53_UIRE_CHECK_SUMMARY',files:files.length,passed,failed,terminal_certificate:false}));
