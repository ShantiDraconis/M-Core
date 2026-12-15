import {readdirSync,readFileSync,mkdirSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
const root='/app',out='/data/formal/cognitive';mkdirSync(out,{recursive:true});
function* walk(d){for(const e of readdirSync(d,{withFileTypes:true})){if(['.git','.lake','node_modules'].includes(e.name))continue;const p=join(d,e.name);if(e.isDirectory())yield* walk(p);else if(e.isFile()&&/\.(lean|md|json|py|mjs)$/.test(e.name))yield p;}}
const families=['NULL','None','Undefined','NaN','sorry','admit','indeterminacy','trivalent','MCNF','operator','constant','convergence','grammar','semantics'];
const records=[];
for(const path of walk(root)){const src=readFileSync(path,'utf8');const matches=families.filter(f=>new RegExp('\\b'+f+'\\b','i').test(src));if(path.endsWith('.lean')||matches.length)records.push({path:path.slice(root.length+1),sha256:createHash('sha256').update(src).digest('hex'),families:matches,quarantined:/Contaminated|NotImported|rascunhos/i.test(path),status:'indexed_not_semantically_verified'});}
writeFileSync(out+'/extension_inventory.json',JSON.stringify({records,complete_semantic_integration:false},null,2));
console.log(JSON.stringify({event:'SD_MCC_EXTENSION_INVENTORY',records:records.length,lean:records.filter(x=>x.path.endsWith('.lean')).length,coverage:Object.fromEntries(families.map(f=>[f,records.filter(x=>x.families.includes(f)).length])),terminal_certificate:false}));
