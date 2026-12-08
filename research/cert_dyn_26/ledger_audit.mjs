function groups(){return Array.from({length:11},(_,g)=>Array.from({length:Math.min(8,81-8*g)},(_,i)=>8*g+i))}

function audit(p,receipts){
 if(!p||p.status!=="completed"||p.radius!==16||p.grid!==30||p.visit!==12||p.solution.length!==81||!p.solution.every(d=>Number.isInteger(d)&&d>=1&&d<=9))throw Error("producer");
 if(receipts.length!==11)throw Error("group count");
 const gs=groups(),seen=new Set();let certified=0,allComplete=true;
 for(const r of receipts){
  if(!Number.isInteger(r.group)||r.group<0||r.group>=11||seen.has(r.group))throw Error("group index");
  seen.add(r.group);
  const expected=gs[r.group];
  if(r.region!==p.region||r.image!==p.image||r.model!==p.model||r.root!==p.root||r.archive!==p.archive)throw Error("binding");
  if(r.cells.join(",")!==expected.join(","))throw Error("cell roster");
  if(r.status!=="completed"){allComplete=false;continue}
  if(r.rows.length!==expected.length)throw Error("row count");
  if(r.path_ns>25000000000n||r.path_ns<0n)throw Error("path budget");
  for(let j=0;j<expected.length;j++){
   const a=r.rows[j],c=expected[j];
   if(a.cell!==c||a.digit!==p.solution[c]||a.margins.length!==6||a.margins.some(m=>typeof m!=="bigint"))throw Error("row target");
   const ok=a.margins.some(m=>m>0n);
   if(a.certified!==ok)throw Error("sign");
   certified+=Number(ok);
  }
 }
 return {certified,full:allComplete&&certified===81};
}

function fixture(seed){
 const p={status:"completed",radius:16,grid:30,visit:12,root:`r${seed}`,region:`B${seed}`,image:`E${seed}`,model:"M",archive:`A${seed}`,solution:Array.from({length:81},(_,i)=>1+(i+seed)%9)};
 const rs=groups().map((cells,group)=>({group,cells,root:p.root,region:p.region,image:p.image,model:p.model,archive:p.archive,status:"completed",path_ns:20000000000n,rows:cells.map(cell=>({cell,digit:p.solution[cell],margins:[-5n,0n,3n,-1n,-2n,-3n],certified:true}))}));
 return [p,rs];
}

function copy(x){if(Array.isArray(x))return x.map(copy);if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,copy(v)]));return x}

function run(){
 let valid=0,mutations=0,incomplete=0,zero=0,signs=0;
 for(let k=0;k<128;k++){
  const [p,rs]=fixture(k),a=audit(p,rs);
  if(a.certified!==81||!a.full)throw Error("valid ledger");valid++;signs+=81;
  const variants=[
   r=>r.pop(),r=>r[10].group=9,r=>r[0].image+="x",r=>r[1].region+="x",r=>r[2].model+="x",r=>r[3].root+="x",r=>r[4].archive+="x",r=>r[5].cells.reverse(),r=>r[6].rows.pop(),r=>r[7].rows[0].digit=r[7].rows[0].digit%9+1,r=>r[8].rows[0].certified=false,r=>r[9].path_ns=25000000001n
  ];
  for(const mutate of variants){const v=copy(rs);mutate(v);let rejected=false;try{audit(p,v)}catch(e){rejected=true}if(!rejected)throw Error("mutation accepted");mutations++}
  const b=copy(rs);b[10].status="timeout";b[10].rows=[];const x=audit(p,b);if(x.full||x.certified!==80)throw Error("timeout accepted");incomplete++;
  const c=copy(rs);c[0].rows[0].margins=[0n,0n,-1n,-2n,-3n,-4n];c[0].rows[0].certified=false;const y=audit(p,c);if(y.full||y.certified!==80)throw Error("zero accepted");zero++;
 }
 return {schema:"cert-dyn-26-ledger-audit-v1",fixtures:valid,exact_positive_cell_checks:signs,malformed_ledgers_rejected:mutations,censored_controls:incomplete,zero_margin_controls:zero,scope:"constructed exact receipt coverage, binding, strict signs and cap checks; numerical soundness of producer/readout remains external"};
}

console.log(JSON.stringify(run(),null,2));
