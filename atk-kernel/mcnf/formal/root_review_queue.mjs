import fs from 'node:fs';
const base='/data/formal', g=JSON.parse(fs.readFileSync(base+'/dependency-candidates.json','utf8'));
const reverse=new Map();
for(const e of g.edges){if(!reverse.has(e.to))reverse.set(e.to,new Set());reverse.get(e.to).add(e.from);}
function impact(p){const seen=new Set([p]),q=[p];while(q.length){for(const x of reverse.get(q.pop())||[]){if(!seen.has(x)){seen.add(x);q.push(x);}}}return seen.size-1;}
const queue=g.review.map(r=>({path:r.path,flags:r.flags,dependent_candidates:impact(r.path),state:'REVIEW_REQUIRED'})).sort((a,b)=>b.dependent_candidates-a.dependent_candidates||a.path.localeCompare(b.path));
const external=g.unresolved.filter(x=>/^(Mathlib|Lean|Init|Std|Batteries|Aesop|Qq|ProofWidgets|Plausible|ImportGraph|LeanSearchClient)(\.|$)/.test(x.module));
const other=g.unresolved.filter(x=>!external.includes(x));
fs.writeFileSync(base+'/root-review-queue.json',JSON.stringify({scope:'lexical prioritization only',queue,external_candidates:external,other_unresolved:other,ambiguous:g.ambiguous,certificate:false},null,2));
console.log(JSON.stringify({review_queue:queue.length,external_candidates:external.length,other_unresolved:other.length,top:queue.slice(0,5).map(x=>({path:x.path,impact:x.dependent_candidates})),certificate:false}));
