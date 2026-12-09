import {spawnSync} from 'node:child_process';
import {mkdirSync,writeFileSync,existsSync} from 'node:fs';
import {createHash} from 'node:crypto';
const dir='/data/formal/cognitive/generated';mkdirSync(dir,{recursive:true});
let verified=0,attempted=0;
for(const m of [3,4,5,7,8,9,11,16])for(let a=0;a<m;a++)for(let b=a;b<m;b++){
 const c=(a+b)%m;
 const statement='(x y : Nat) (hx : x % '+m+' = '+a+') (hy : y % '+m+' = '+b+') : (x+y) % '+m+' = '+c;
 const source='import Lean\ntheorem generated '+statement+' := by omega\n#print axioms generated\n';
 const hash=createHash('sha256').update(source).digest('hex'),file=dir+'/'+hash+'.lean';
 if(existsSync(file+'.verified'))continue;
 if(attempted>=24)break;
 attempted++;writeFileSync(file,source);
 const r=spawnSync('lean',[file],{encoding:'utf8',timeout:15000,maxBuffer:1048576});
 const log=(r.stdout||'')+(r.stderr||'');
 const ax=log.match(/'generated' depends on axioms: \[([^\]]*)\]/);
 const ok=r.status===0&&!/sorryAx|error:|warning:/.test(log)&&(ax?ax[1].split(',').every(x=>['propext','Quot.sound','Classical.choice'].includes(x.trim())):log.includes("'generated' does not depend on any axioms"));
 writeFileSync(file+'.log',log);
 if(ok){verified++;writeFileSync(file+'.verified',JSON.stringify({hash,statement,terminal_certificate:false}));}
}
console.log(JSON.stringify({event:'SD_MCC_SYMBOLIC_GENERATION',attempted,verified,terminal_certificate:false}));
