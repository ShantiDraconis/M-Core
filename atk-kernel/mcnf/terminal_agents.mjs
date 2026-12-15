#!/usr/bin/env node
import {readFileSync} from 'node:fs';
function inspect(gates,record,req){
 const expected=["RH","Beal","NS","PNP","Hodge","BSD","YM"];
 if(!Array.isArray(gates)||!Array.isArray(record.linhas)||gates.length!==7||record.linhas.length!==7||new Set(gates.map(x=>x.id)).size!==7||new Set(record.linhas.map(x=>x.id)).size!==7||expected.some(x=>!gates.some(g=>g.id===x)||!record.linhas.some(l=>l.id===x)))throw Error("incomplete terminal registry");
 const lines=gates.map(g=>{
 const l=record.linhas.find(x=>x.id===g.id),v=l.vetor_proved;
 if(!v||Object.keys(v).length!==req.length||req.some(k=>![0,1,2].includes(v[k])))throw Error("invalid proof vector "+g.id);
 return {line:g.id,statement:g.statement_root,producer:g.producer,obligations:g.obligations,bridges:g.bridges,link:g.linking,recorded_gap:req.reduce((n,k)=>n+2-v[k],0),missing:req.filter(k=>v[k]!==2),saved_positive_claim:l.declara_certificado===true&&l.verde===true&&req.every(k=>v[k]===2),gate_file:g.gate_file,gate_theorem:g.gate_theorem,actual_certificate_verified:false};
 });
 const open=lines.filter(l=>!l.saved_positive_claim);
 return {scope:"saved registry observations only; no live Lean run or authenticated terminal certificate",lines,agents:{
 "SDX09":{target:"FINAL_ROOT GREEN",saved_positive_claims:lines.length-open.length,missing_positive_lines:open.map(l=>l.line),root_assembly:"not attempted without actual proof terms"},
 "SDX10":{target:"OPEN MATH FALSE",obligations_to_investigate:open.flatMap(l=>l.obligations.map(o=>({line:l.line,id:o,scope:"manifest obligation, alternative faithful route permitted"}))),note:"not a proof that every historical obligation is mathematically open"},
 "SDX11":{target:"CLOSED MATH TRUE",review_packets:lines.map(l=>({line:l.line,missing:l.missing,model_link:l.link,gate:l.gate_theorem})),audit_freshness_claim:record.auditor_rodado===true,actual_certificate_verified:false}
 },certificate_issued:false,terminal_flags_modified:false};
}
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
const req=["enunciadoFixado","semHipoteses","quantificadores","dominio","dependenciasProvadas","semCircularidade","teoremaDeclarado","compila","axiomasPadrao","semSorryAxiom","tipoOficial","ligacaoFechada","fidelidadeSemantica","auditorRecalculou"];
const specs=read('./terminal_agents.json');
const r=inspect(read('../scripts/terminal_gates.json').lines,read('./registro_calculado.json'),req);
const id=process.argv[2];
if(id&&!specs.some(s=>s.id===id))throw Error('unknown terminal agent');
console.log(JSON.stringify(id?{contract:specs.find(s=>s.id===id),report:r.agents[id],scope:r.scope,certificate_issued:false}:r,null,2));
