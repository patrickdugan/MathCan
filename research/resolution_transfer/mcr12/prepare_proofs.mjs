import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const root=process.argv[2]||'research/resolution_transfer';
const out=process.argv[3]||'/tmp/mcr12';
const policy=JSON.parse(fs.readFileSync(path.join(root,'mcr12/policy.json'),'utf8'));
const sha=s=>crypto.createHash('sha256').update(s).digest('hex');
const catalog=[],files=[],names=new Set();
fs.mkdirSync(path.join(out,'instrumented'),{recursive:true});
for(const [index,source] of policy.lean_files.entries()){
  const original=fs.readFileSync(path.join(root,source),'utf8');
  const lines=original.split('\n'),dest=[],ns=[];
  const file=String(index).padStart(2,'0')+'_'+path.basename(source);
  const reports=new Set(lines.flatMap(l=>{const m=l.match(/^#print axioms (\S+)\s*$/);return m?[m[1]]:[]}));
  for(let i=0;i<lines.length;){
    const line=lines[i];
    const n=line.match(/^namespace (\S+)\s*$/),e=line.match(/^end(?: (\S+))?\s*$/);
    if(n)ns.push(n[1]);else if(e){if(!ns.length||e[1]&&e[1]!==ns.at(-1))throw Error('namespace mismatch '+source);ns.pop()}
    const m=line.match(/^theorem (\S+)(?:\s|$)/);
    if(!m){dest.push(line);i++;continue}
    const start=i,full=[...ns,m[1]].join('.');
    if(names.has(full)||!reports.has(full))throw Error('missing or duplicate axiom report '+full);
    names.add(full);
    const header=[];
    while(i<lines.length){header.push(lines[i++]);if(/:=\s*(?:by)?\s*$/.test(header.at(-1)))break}
    if(!/:=\s*(?:by)?\s*$/.test(header.at(-1)))throw Error('unsupported declaration header '+full);
    const isTactic=/:=\s*by\s*$/.test(header.at(-1));
    const statement=header.join('\n').replace(/\s*:=\s*(?:by)?\s*$/,'');
    const proof=[];
    while(i<lines.length&&(!lines[i].trim()||/^\s/.test(lines[i])))proof.push(lines[i++]);
    while(proof.length&&!proof.at(-1).trim())proof.pop();
    if(!proof.length)throw Error('empty proof '+full);
    const bodyIndent=proof[0].match(/^\s*/)[0];
    if(bodyIndent.length<2)throw Error('unsupported proof indentation '+full);
    const tracePoints=[];
    const emitTrace=(indent,kind,proofLine)=>{
      dest.push(indent+'trace_state');
      tracePoints.push({line:dest.length,kind,original_proof_line:proofLine});
    };
    if(isTactic){
      dest.push(...header);
      emitTrace(bodyIndent,'initial',null);
      for(let j=0;j<proof.length;j++){
        if(j>0&&/^\s+omega\s*$/.test(proof[j]))emitTrace(proof[j].match(/^\s*/)[0],'before_omega',j+1);
        dest.push(proof[j]);
      }
    }else{
      if(proof.length!==1)throw Error('unsupported multiline term '+full);
      dest.push(...header.slice(0,-1),header.at(-1).replace(/:=\s*$/,':= by'));
      emitTrace(bodyIndent,'initial',null);
      dest.push(bodyIndent+'exact '+proof[0].trimStart());
    }
    dest.push('');
    catalog.push({declaration:full,source,source_sha256:sha(original),source_line:start+1,
      source_prefix_sha256:sha(lines.slice(0,start).join('\n')+'\n'),
      statement,proof_kind:isTactic?'tactic':'term',proof_source:proof.join('\n'),
      instrumented_file:file,trace_points:tracePoints,proof_status:'pending_replay',evaluation_eligible:false});
  }
  if(reports.size!==catalog.filter(x=>x.source===source).length)throw Error('unmatched report '+source);
  fs.writeFileSync(path.join(out,'instrumented',file),dest.join('\n'));
  files.push({source,file,sha256:sha(original),declarations:reports.size});
}
if(catalog.length!==130)throw Error('expected 130 declarations, found '+catalog.length);
fs.writeFileSync(path.join(out,'catalog.jsonl'),catalog.map(x=>JSON.stringify(x)).join('\n')+'\n');
fs.writeFileSync(path.join(out,'files.json'),JSON.stringify(files,null,2)+'\n');
console.log(JSON.stringify({declarations:catalog.length,trace_points:catalog.reduce((s,x)=>s+x.trace_points.length,0),files:files.length}));
