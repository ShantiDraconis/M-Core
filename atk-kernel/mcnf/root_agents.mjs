#!/usr/bin/env node
import {readFileSync,existsSync} from 'node:fs';
function diagnose(g,rec,report,rootExists){
 const expected=["RH","Beal","NS","PNP","Hodge","BSD","YM"];
 const ids=g.lines.map(l=>l.id),rid=rec.linhas.map(l=>l.id);
 if(ids.length!==7||rid.length!==7||new Set(ids).size!==7||new Set(rid).size!==7||expected.some(k=>!ids.includes(k)||!rid.includes(k)))throw Error("manifest/record must contain exactly seven lanes");
 const req=["enunciadoFixado","semHipoteses","quantificadores","dominio","dependenciasProvadas","semCircularidade","teoremaDeclarado","compila","axiomasPadrao","semSorryAxiom","tipoOficial","ligacaoFechada","fidelidadeSemantica","auditorRecalculou"];
 const rows=g.lines.map(l=>{
  const r=rec.linhas.find(x=>x.id===l.id),v=r.vetor_proved;
  if(!v||Object.keys(v).length!==14||req.some(k=>![0,1,2].includes(v[k])))throw Error("invalid vector "+l.id);
  const gap=req.reduce((s,k)=>s+2-v[k],0);if(gap!==r.distancia_proved)throw Error("stored gap mismatch "+l.id);
  const obligations=l.obligations.map(id=>({id,status:r.obrigacoes?.[id]??"UNKNOWN"}));
  const bridges=l.bridges.map(id=>({id,status:r.pontes?.[id]??"UNKNOWN"}));
  return {line:l.id,statement:l.statement_root,producer:l.producer,gate:l.gate_file,theorem:l.gate_theorem,gap,coordinates_open:req.filter(k=>v[k]!==2),recorded_certified:r.declara_certificado===true,recorded_green:r.verde===true,gate_present:r.portao_arquivo_existe===true,obligations,bridges,link:l.linking?{id:l.linking,status:r.ligacao_status??"UNKNOWN"}:null,subgates:(l.subgates||[]).map(s=>({id:s.id,statement:s.statement_root??s.statement,gate:s.gate_file}))};
 });
 const open=rows.flatMap(r=>r.obligations.filter(o=>o.status!=="CLOSED").map(o=>({...o,line:r.line})));
 const links=rows.filter(r=>r.link&&r.link.status!=="CLOSED").map(r=>({...r.link,line:r.line}));
 const bridges=rows.flatMap(r=>r.bridges.filter(b=>!["CLOSED","PROVADA_NO_KERNEL"].includes(b.status)).map(b=>({...b,line:r.line})));
 const blockers=rows.filter(r=>!r.recorded_certified||!r.recorded_green||r.gap!==0);
 return {scope:"saved records only; no fresh auditor or proof verification",observed:{UNIVERSAL_GREEN:report.UNIVERSAL_GREEN??null,CLOSED_MATH:report.CLOSED_MATH??null,OPEN_MATH:typeof report.CLOSED_MATH==="boolean"?!report.CLOSED_MATH:null,OPEN_MATH_source:"complement of saved CLOSED_MATH, not a fresh report",FINAL_ROOT:report.FINAL_ROOT??null,fresh_audit:false},agents:{SDR01:{open_obligations:open,open_links:links,open_bridges:bridges,lanes:rows.map(r=>({line:r.line,producer:r.producer,coordinates_open:r.coordinates_open,task:"prove a sufficient route or identify first unresolved inference; do not require obsolete routes"}))},SDR02:{target:g.final_root.statement_root,gate:g.final_root.gate_file,theorem:g.final_root.gate_theorem,gate_file_observed:rootExists,blocking_lines:blockers.map(r=>r.line),subgates:rows.flatMap(r=>r.subgates),next:"construct candidate master proof from genuine models and positive endpoint proofs"},SDR03:{recorded_green:rows.filter(r=>r.recorded_green).length,total:7,recorded_certified:rows.filter(r=>r.recorded_certified).length,blocking_lines:blockers.map(r=>r.line),root_gate_present:rootExists,action:"request independent current audit; consume its output, never manufacture root hash",certificate_issued:false}},stored_gap:rows.reduce((s,r)=>s+r.gap,0),certificate_issued:false};
}
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8'));
const gates=read('../scripts/terminal_gates.json'),rec=read('./registro_calculado.json'),report=read('./relatorio_agente.json'),roles=read('./root_agents.json');
const r=diagnose(gates,rec,report,existsSync(new URL('../'+gates.final_root.gate_file,import.meta.url)));
const id=process.argv[2];
if(id&&id!=='all'&&!roles.some(a=>a.id===id))throw Error('unknown root agent');
console.log(JSON.stringify(id&&id!=='all'?{role:roles.find(a=>a.id===id),diagnostic:r.agents[id],scope:r.scope,certificate_issued:false}:r,null,2));
