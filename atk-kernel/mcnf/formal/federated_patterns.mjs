import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
const inventory=JSON.parse(readFileSync(process.argv[2],'utf8'));
const hashes=new Map(),names=new Map();
for(const s of inventory.sources)for(const f of s.files||[]){
 const row={repository:s.repository,ref:s.ref,path:f.path};
 for(const [map,key] of [[hashes,f.sha],[names,f.path.split('/').pop()]]){if(!map.has(key))map.set(key,[]);map.get(key).push(row);}
}
const duplicates=[...hashes].filter(([k,v])=>v.length>1);
const patterns=[...names].filter(([k,v])=>new Set(v.map(x=>x.repository)).size>1).map(([name,locations])=>({name,locations,status:'filename_candidate_only'}));
const report={agent:'A38',files:[...hashes.values()].reduce((n,v)=>n+v.length,0),unique_blobs:hashes.size,duplicate_groups:duplicates.length,cross_repository_filename_patterns:patterns.length,patterns,terminal_certificate:false};
mkdirSync('/data/formal',{recursive:true});writeFileSync('/data/formal/federated-patterns.json',JSON.stringify(report,null,2));
const {patterns:omit,...summary}=report;console.log(JSON.stringify(summary));
