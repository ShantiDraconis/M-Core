import {spawnSync} from 'node:child_process';
import {mkdirSync,writeFileSync,existsSync} from 'node:fs';
import {createHash} from 'node:crypto';
const dir='/data/formal/cognitive/conjectures';mkdirSync(dir,{recursive:true});
let counts={TRUE:0,FALSE:0,UNKNOWN:0},attempted=0;
for(const m of [3,4,5,7,8,9,11,16])for(const op of ['+','*'])for(let a=0;a<m;a++)for(let b=0;b<m;b++)for(const c of [...new Set([0,1,(a+b)%m,(a*b)%m])]){
 if(attempted>=24)continue;
 const value=op==='+'?a+b:a*b;
 const proposition='∀ x y : Nat, x % '+m+' = '+a+' → y % '+m+' = '+b+' → (x '+op+' y) % '+m+' = '+c;
 const id=createHash('sha256').update(proposition).digest('hex'),file=dir+'/'+id;
 if(existsSync(file+'.json'))continue;
 attempted++;
 const refuted=value%m!==c;
 const statement=refuted?'¬ ('+proposition+')':proposition;
 const proof=refuted?'intro h\n  have bad := h '+a+' '+b+' (by decide) (by decide)\n  omega':op==='+'?'intro x y hx hy\n  omega':'intro x y hx hy\n  rw [Nat.mul_mod, hx, hy]\n  decide';
 const source='import Lean\ntheorem candidate : '+statement+' := by\n  '+proof+'\n#print axioms candidate\n';
 writeFileSync(file+'.lean',source);
 const r=spawnSync('lean',[file+'.lean'],{encoding:'utf8',timeout:15000,maxBuffer:1048576});
 const log=(r.stdout||'')+(r.stderr||'');
 const ax=log.match(/'candidate' depends on axioms: \[([^\]]*)\]/);
 const ok=r.status===0&&!/sorryAx|error:|warning:/.test(log)&&(ax?ax[1].split(',').every(x=>['propext','Quot.sound','Classical.choice'].includes(x.trim())):log.includes("'candidate' does not depend on any axioms"));
 const truth=ok?(refuted?'FALSE':'TRUE'):'UNKNOWN';counts[truth]++;
 writeFileSync(file+'.log',log);writeFileSync(file+'.json',JSON.stringify({proposition,truth,witness:refuted?[a,b]:null,verified:ok,sourceSha256:createHash('sha256').update(source).digest('hex'),terminal_certificate:false}));
}
console.log(JSON.stringify({event:'SD_MCC_CONJECTURE_CLASSIFICATION',attempted,counts,terminal_certificate:false}));
