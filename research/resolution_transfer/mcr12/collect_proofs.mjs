import fs from 'node:fs';
import path from 'node:path';
const root=process.argv[2]||'research/resolution_transfer';
const out=process.argv[3]||'/tmp/mcr12';
const policy=JSON.parse(fs.readFileSync(path.join(root,'mcr12/policy.json'),'utf8'));
const catalog=fs.readFileSync(path.join(out,'catalog.jsonl'),'utf8').trimEnd().split('\n').map(JSON.parse);
const allowed=new Set(policy.allowed_axioms),byFile=new Map(),tasks=[],states=[];
for(const x of catalog){
  if(!byFile.has(x.instrumented_file)){
    const log=fs.readFileSync(path.join(out,'logs',x.instrumented_file+'.log'),'utf8');
    const reports=new Map(),infos=new Map(),lines=log.replace(/\r/g,'').split('\n');
    for(let i=0;i<lines.length;i++){
      const l=lines[i],a=l.match(/^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$/);
      if(a){const ax=a[2]?a[2].split(',').map(x=>x.trim()):[];if(reports.has(a[1])||ax.some(x=>!allowed.has(x)))throw Error('axiom gate '+l);reports.set(a[1],ax);continue}
      const d=l.match(/^.*\.lean:(\d+):\d+: (info|warning|error):\s*(.*)$/);
      if(!d)continue;
      if(d[2]==='error')throw Error('Lean error '+l);
      if(d[2]!=='info')continue;
      const body=[d[3]];
      for(let j=i+1;j<lines.length;j++){
        if(/^.*\.lean:\d+:\d+: (?:info|warning|error):/.test(lines[j])||/^'[^']+' (?:depends on axioms:|does not depend on any axioms)/.test(lines[j]))break;
        body.push(lines[j]);
      }
      const line=Number(d[1]);
      if(!infos.has(line))infos.set(line,[]);
      infos.get(line).push(body.join('\n').trim());
    }
    byFile.set(x.instrumented_file,{reports,infos});
  }
  const {reports,infos}=byFile.get(x.instrumented_file);
  if(!reports.has(x.declaration))throw Error('missing axiom report '+x.declaration);
  const axioms=reports.get(x.declaration);
  for(const [j,t] of x.trace_points.entries()){
    const candidates=infos.get(t.line)||[];
    if(candidates.length!==1||!candidates[0].includes('⊢'))throw Error('missing or ambiguous proof state '+x.declaration+' line '+t.line+' '+JSON.stringify(candidates));
    states.push({id:x.declaration+'#'+j,declaration:x.declaration,kind:t.kind,source:x.source,
      source_sha256:x.source_sha256,source_prefix_sha256:x.source_prefix_sha256,
      proof_state:candidates[0],proof_line:t.original_proof_line,
      axioms,lean_status:'kernel_verified_replay',evaluation_eligible:false});
  }
  tasks.push({...x,axioms,proof_status:'kernel_verified_replay',initial_state_id:x.declaration+'#0'});
}
const specs=JSON.parse(fs.readFileSync(path.join(root,'mcr12/transfer_pairs.json'),'utf8'));
const lookup=new Map(tasks.map(t=>[t.declaration,t])),stateLookup=new Map(states.map(t=>[t.id,t]));
const transfer=specs.map((p,i)=>{
  const a=lookup.get(p.source),b=lookup.get(p.target);
  if(!a||!b||a.source===b.source)throw Error('invalid cross-file transfer pair '+JSON.stringify(p));
  return {id:'MCR12-T'+String(i+1).padStart(2,'0'),source_declaration:a.declaration,source_statement:a.statement,
    source_state:stateLookup.get(a.initial_state_id).proof_state,target_declaration:b.declaration,
    target_statement:b.statement,target_state:stateLookup.get(b.initial_state_id).proof_state,
    target_source:b.source,target_source_prefix_sha256:b.source_prefix_sha256,
    mechanism:p.mechanism,prompt:p.prompt,answer_key_reference:b.declaration,
    target_axioms:b.axioms,lean_status:'kernel_verified_target',evaluation_eligible:false,
    exposure:'public_source_training_or_development_only'};
});
const emit=(name,rows)=>fs.writeFileSync(path.join(out,name),rows.map(x=>JSON.stringify(x)).join('\n')+'\n');
emit('verified_proof_tasks.jsonl',tasks);
emit('proof_states.jsonl',states);
emit('transfer_tasks.jsonl',transfer);
const receipt={declarations:tasks.length,axiom_free:tasks.filter(x=>!x.axioms.length).length,
  states:states.length,initial_states:states.filter(x=>x.kind==='initial').length,
  intermediate_states:states.filter(x=>x.kind!=='initial').length,
  cross_domain_tasks:transfer.length,evaluation_eligible:0};
fs.writeFileSync(path.join(out,'proof_receipt.json'),JSON.stringify(receipt,null,2)+'\n');
console.log(JSON.stringify(receipt));
