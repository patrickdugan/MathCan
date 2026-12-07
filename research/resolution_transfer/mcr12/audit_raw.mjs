import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const root=process.argv[2]||'research/resolution_transfer';
const out=process.argv[3]||'/tmp/mcr12';
const policy=JSON.parse(fs.readFileSync(path.join(root,'mcr12/policy.json'),'utf8'));
function audit(policy,files){
 const groupOf=new Map(),ids=new Set(),payloads=new Map(),inputs=new Map(),supplements=new Map(),rows=[],stats={records:0,unique_ids:0,exact_duplicate_payloads:0,repeated_family_inputs:0,conflicting_family_inputs:0,supplemental_links:0,by_family:{},by_group:{},by_route:{},by_source:{}};
 for(const [group,families] of Object.entries(policy.groups))for(const f of families){if(groupOf.has(f))throw Error("family assigned twice");groupOf.set(f,group)}
 const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 for(const {path,content} of files){
   const lines=content.trimEnd().split("\n");stats.by_source[path]=lines.length;
   for(let i=0;i<lines.length;i++){
     const x=JSON.parse(lines[i]),group=groupOf.get(x.family);
     if(!group||ids.has(x.id)||x.evaluation_eligible!==false||x.lean_status!=="unverified"||x.corpus_status!=="raw_unpartitioned")throw Error("invalid raw record "+x.id);
     ids.add(x.id);stats.records++;
     const route=policy.provisional_routing[group];
     for(const [key,part] of [["by_family",x.family],["by_group",group],["by_route",route]])stats[key][part]=(stats[key][part]||0)+1;
     const payload=canonical([x.family,x.input,x.target]),inKey=canonical([x.family,x.input]),target=canonical(x.target);
     if(payloads.has(payload))stats.exact_duplicate_payloads++;else payloads.set(payload,x.id);
     if(inputs.has(inKey)){stats.repeated_family_inputs++;if(inputs.get(inKey)!==target)stats.conflicting_family_inputs++}else inputs.set(inKey,target);
     const entry={id:x.id,source:path,line:i+1,family:x.family,mechanism_group:group,provisional_route:route,duplicate_of:payloads.get(payload)===x.id?null:payloads.get(payload),evaluation_eligible:false};
     if(x.family==="zero_product_stratum"||x.family==="completed_zero_product_stratum"){
       const a=x.input,k=[a.m,a.n,a.r,a.a,a.b].join(":");entry.shared_template="zero-product:"+k;
       if(x.family==="zero_product_stratum")supplements.set(k,x.id);
       else{if(!supplements.has(k))throw Error("unlinked supplemental row");entry.supplement_of=supplements.get(k);stats.supplemental_links++}
     }
     rows.push(entry);
   }
 }
 stats.unique_ids=ids.size;
 if(stats.records!==2059||stats.supplemental_links!==264||stats.conflicting_family_inputs!==0||groupOf.size!==Object.keys(stats.by_family).length)throw Error("corpus inventory mismatch "+JSON.stringify(stats));
 return {rows,stats};
}
const files=policy.registry.map(({path:p,git_blob_sha})=>{const data=fs.readFileSync(path.join(root,p));const actual=crypto.createHash('sha1').update(Buffer.from('blob '+data.length+String.fromCharCode(0))).update(data).digest('hex');if(actual!==git_blob_sha)throw Error('source blob mismatch '+p);return {path:p,content:data.toString('utf8')}});
const result=audit(policy,files);fs.mkdirSync(out,{recursive:true});fs.writeFileSync(path.join(out,'raw_manifest.jsonl'),result.rows.map(x=>JSON.stringify(x)).join('\n')+'\n');fs.writeFileSync(path.join(out,'raw_receipt.json'),JSON.stringify(result.stats,null,2)+'\n');console.log(JSON.stringify(result.stats));
