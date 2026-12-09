import {spawnSync} from 'node:child_process';
import {mkdirSync,writeFileSync,existsSync} from 'node:fs';
import {createHash} from 'node:crypto';
const dir='/data/formal/cognitive/abstract';mkdirSync(dir,{recursive:true});
const goals=[];
for(let n=2;n<=6;n++){
 const ps=Array.from({length:n},(_,i)=>'P'+i);
 goals.push({family:'composition',statement:'('+ps.join(' ')+' : Prop) '+ps.slice(0,-1).map((x,i)=>'(h'+i+' : '+x+' → '+ps[i+1]+')').join(' ')+' (h : P0) : '+ps[n-1],proof:'exact '+ps.slice(0,-1).reduce((s,_,i)=>'h'+i+' ('+s+')','h')});
 goals.push({family:'inequality',statement:'(a b : Nat) (h : a ≤ b) : '+n+' * a ≤ '+n+' * b',proof:'omega'});
 goals.push({family:'discrete_limit',statement:'(f : Nat → Nat) (h : ∀ i j, i ≤ j → f i ≤ f j) (N : Nat) (hz : ∀ j, N ≤ j → f j < 1) : ∀ i, f i = 0',proof:'intro i\n  have hh := h i (max i N) (Nat.le_max_left _ _)\n  have zz := hz (max i N) (Nat.le_max_right _ _)\n  omega'});
}
let attempted=0,verified=0;
for(const g of goals){
 const source='import Lean\ntheorem candidate '+g.statement+' := by\n  '+g.proof+'\n#print axioms candidate\n';
 const hash=createHash('sha256').update(source).digest('hex'),file=dir+'/'+hash;
 if(existsSync(file+'.verified'))continue;
 attempted++;writeFileSync(file+'.lean',source);
 const r=spawnSync('lean',[file+'.lean'],{encoding:'utf8',timeout:20000,maxBuffer:1048576});
 const log=(r.stdout||'')+(r.stderr||'');const ax=log.match(/'candidate' depends on axioms: \[([^\]]*)\]/);
 const ok=r.status===0&&!/sorryAx|error:|warning:/.test(log)&&(ax?ax[1].split(',').every(x=>['propext','Quot.sound','Classical.choice'].includes(x.trim())):log.includes("'candidate' does not depend on any axioms"));
 writeFileSync(file+'.log',log);if(ok){verified++;writeFileSync(file+'.verified',JSON.stringify({...g,hash,terminal_certificate:false}));}
}
console.log(JSON.stringify({event:'SD_MCC_ABSTRACT_GENERATION',attempted,verified,terminal_certificate:false}));
