import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import {spawnSync} from 'node:child_process';

const root=process.argv[2]||'research/resolution_transfer';
const corpus=process.argv[3]||'/tmp/mcr12';
const out=process.argv[4]||'/tmp/mcr21';
const read=p=>fs.readFileSync(p,'utf8');
const jsonl=p=>read(p).trimEnd().split('\n').filter(Boolean).map(JSON.parse);
const emit=(p,rows)=>fs.writeFileSync(p,rows.map(x=>JSON.stringify(x)).join('\n')+'\n');
const sha=x=>crypto.createHash('sha256').update(x).digest('hex');
const policy=JSON.parse(read(path.join(root,'mcr12/policy.json')));
const allowed=new Set(policy.allowed_axioms);
const catalog=jsonl(path.join(corpus,'verified_proof_tasks.jsonl'));
const transfer=jsonl(path.join(corpus,'transfer_tasks.jsonl'));
const lookup=new Map(catalog.map(x=>[x.declaration,x]));
if(lookup.size!==catalog.length||catalog.some(x=>x.proof_status!=='kernel_verified_replay'||x.evaluation_eligible!==false))throw Error('unverified corpus');
const targets=new Map();
for(const p of transfer){
  if(p.lean_status!=='kernel_verified_target'||p.evaluation_eligible!==false)throw Error('unverified pair');
  if(!targets.has(p.target_declaration))targets.set(p.target_declaration,[]);
  targets.get(p.target_declaration).push(p);
}
fs.mkdirSync(path.join(out,'cases'),{recursive:true});
fs.mkdirSync(path.join(out,'logs'),{recursive:true});
const prompts=[],answers=[],results=[];
function namespaceStack(prefix){
  const ns=[];
  for(const l of prefix.split('\n')){
    const n=l.match(/^namespace (\S+)\s*$/),e=l.match(/^end(?: (\S+))?\s*$/);
    if(n)ns.push(n[1]);else if(e){if(!ns.length||e[1]&&e[1]!==ns.at(-1))throw Error('unbalanced prefix');ns.pop()}
  }
  return ns;
}
function inspect(run,expected){
  const messages=[];
  if(run.error)return {accepted:false,reason:run.error.code==='ETIMEDOUT'?'timeout':'process_error',axioms:null};
  if(run.signal)return {accepted:false,reason:'signal',axioms:null};
  for(const line of (run.stdout||'').trim().split('\n').filter(Boolean)){
    try{messages.push(JSON.parse(line))}catch(e){return {accepted:false,reason:'non_json_diagnostic',axioms:null}}
  }
  if(run.status!==0||messages.some(m=>m.severity==='error'))return {accepted:false,reason:'lean_rejected',axioms:null};
  if((run.stderr||'').trim())return {accepted:false,reason:'unexpected_stderr',axioms:null};
  const reports=[];
  for(const m of messages){
    const r=String(m.data??'').trim().match(/^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$/);
    if(r&&r[1]===expected)reports.push(r[2]?r[2].split(',').map(x=>x.trim()):[]);
  }
  if(reports.length!==1)return {accepted:false,reason:'missing_or_ambiguous_axiom_report',axioms:null};
  const axioms=reports[0];
  if(axioms.some(a=>!allowed.has(a)))return {accepted:false,reason:'forbidden_axiom',axioms};
  return {accepted:true,reason:'kernel_checked_allowed_axioms',axioms};
}
for(const [decl,pairs] of targets){
  const t=lookup.get(decl);if(!t)throw Error('missing verified target '+decl);
  const source=read(path.join(root,t.source)),lines=source.split('\n');
  const prefix=lines.slice(0,t.source_line-1).join('\n')+'\n';
  if(sha(source)!==t.source_sha256||sha(prefix)!==t.source_prefix_sha256)throw Error('source hash mismatch '+decl);
  const original=t.statement.match(/^theorem (\S+)/)?.[1];
  if(!original||!decl.endsWith('.'+original))throw Error('bad statement '+decl);
  // Original target and later declarations are absent. Earlier declarations
  // remain as legitimate dependencies, and may contain related public solutions.
  if(prefix.split('\n').some(l=>l.startsWith('theorem '+original+' ' )||l.startsWith('theorem '+original+' :')||l===('theorem '+original)))throw Error('target present in prefix');
  const ns=namespaceStack(prefix),name='mcr21_candidate',full=[...ns,name].join('.');
  if(prefix.includes(name))throw Error('candidate name collision');
  const statement=t.statement.replace(/^theorem \S+/, 'theorem '+name);
  const suffix='\n\n#print axioms '+name+'\n'+ns.slice().reverse().map(n=>'end '+n).join('\n')+'\n';
  const id='MCR21-'+String(prompts.length+1).padStart(3,'0');
  const examples=pairs.map(p=>{
    const s=lookup.get(p.source_declaration);
    if(!s||s.source===t.source)throw Error('bad exemplar');
    return {pair_id:p.id,source_declaration:s.declaration,source_statement:s.statement,source_proof_kind:s.proof_kind,source_proof:s.proof_source,mechanism:p.mechanism,prompt:p.prompt};
  });
  prompts.push({id,target_declaration:decl,source:t.source,source_sha256:t.source_sha256,source_prefix_sha256:t.source_prefix_sha256,context_source:prefix,statement,initial_goal_ref:t.initial_state_id,examples,evaluation_eligible:false,exposure:'public_source_smoke_only'});
  const oracle=(t.proof_kind==='tactic'?' := by\n':' :=\n')+t.proof_source;
  answers.push({id,target_declaration:decl,proof_kind:t.proof_kind,proof_source:t.proof_source,source_axioms:t.axioms});
  const candidates=[
    ['oracle',oracle],
    ['fixed_tactics',' := by\n  first | assumption | rfl | decide | omega'],
    ['wrong_type',' := by\n  exact (0 : Nat)'],
    ['forbidden_sorry',' := by\n  sorry']
  ];
  for(const [arm,proof] of candidates){
    const file=path.join(out,'cases',id.replace('-','_')+'_'+arm+'.lean');
    const code=prefix+statement+proof+suffix;
    fs.writeFileSync(file,code);
    const run=spawnSync('lean',['--json',file],{encoding:'utf8',timeout:30000,maxBuffer:8*1024*1024});
    const verdict=inspect(run,full);
    fs.writeFileSync(path.join(out,'logs',id+'_'+arm+'.json'),JSON.stringify({status:run.status,signal:run.signal,error:run.error?.message||null,stdout:run.stdout||'',stderr:run.stderr||''},null,2)+'\n');
    results.push({id,target_declaration:decl,arm,candidate_sha256:sha(code),...verdict});
    if(arm==='oracle'&&!verdict.accepted)throw Error('oracle rejected '+decl+' '+verdict.reason);
    if(arm==='wrong_type'&&(verdict.accepted||verdict.reason!=='lean_rejected'))throw Error('wrong-type control not explicitly rejected '+decl+' '+verdict.reason);
    if(arm==='forbidden_sorry'&&(verdict.accepted||verdict.reason!=='forbidden_axiom'||!verdict.axioms.includes('sorryAx')))throw Error('sorry control did not hit axiom gate '+decl+' '+JSON.stringify(verdict));
  }
}
emit(path.join(out,'prompt_tasks.jsonl'),prompts);
emit(path.join(out,'answer_keys.jsonl'),answers);
emit(path.join(out,'attempts.jsonl'),results);
const by_arm={};
for(const x of results){const a=by_arm[x.arm]??={attempts:0,accepted:0,rejected:0,reasons:{}};a.attempts++;a[x.accepted?'accepted':'rejected']++;a.reasons[x.reason]=(a.reasons[x.reason]||0)+1}
const receipt={transfer_pairs:transfer.length,unique_target_tasks:prompts.length,attempts:results.length,by_arm,evaluation_eligible:0,claim:'public-source deterministic tactic smoke; no model accuracy estimate'};
fs.writeFileSync(path.join(out,'receipt.json'),JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify(receipt));
