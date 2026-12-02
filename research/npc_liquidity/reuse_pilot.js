// NPC-05E: deterministic synthetic pilot. Run with node research/npc_liquidity/reuse_pilot.js
function run() {
  function rng(seed) { let x=seed>>>0; return ()=>{ x=(Math.imul(1664525,x)+1013904223)>>>0;return x/4294967296; }; }
  function make(root,family,n=36) {
    const rand=rng(root), m=4, integer=(k)=>Math.floor(rand()*k);
    const cert=Array.from({length:m},()=>({setup:4+integer(9),rent:integer(3)}));
    const cap=1+integer(2), reserve=4+integer(15); let key=integer(m), phase=integer(m);
    const qs=[];
    for(let i=0;i<n;i++){
      if(family==="iid") key=integer(m);
      else if(family==="cluster") {if(rand()<0.22) key=(key+1+integer(m-1))%m;}
      else if(family==="alternate") {key=rand()<0.83?(key+1)%m:integer(m);}
      else if(family==="shift") {if(i===Math.floor(n/2)) phase=(phase+2)%m;key=rand()<0.8?phase:integer(m);}
      else throw Error("family");
      const ordinary=3+integer(12), compact=integer(6); qs.push({key,ordinary,compact});
    } return {cert,cap,reserve,qs,family};
  }
  const has=(mask,k)=>Boolean(mask&(1<<k)), size=(mask)=>{let s=0;while(mask){s+=mask&1;mask>>>=1;}return s;};
  function choices(w,mask,net,q){
    const out=[];
    for(const use of [0,1]){
      const pool=mask|(use?(1<<q.key):0), admission=use&&!has(mask,q.key)?w.cert[q.key].setup:0;
      if(w.reserve+net<admission)continue;
      for(let keep=pool;;keep=(keep-1)&pool){
        if(size(keep)<=w.cap&&(!use||has(keep,q.key))){
          let rent=0;for(let k=0;k<w.cert.length;k++)if(has(keep,k))rent+=w.cert[k].rent;
          const value=net-admission+use*(q.ordinary-q.compact)-rent;
          if(w.reserve+value>=0)out.push({mask:keep,value,use});
        }
        if(keep===0)break;
      }
    }
    return out;
  }
  function offline(w) {
    let best=new Map([[0,0]]);
    for(const q of w.qs){const next=new Map();for(const [mask,net] of best)for(const a of choices(w,mask,net,q))if(!next.has(a.mask)||next.get(a.mask)<a.value)next.set(a.mask,a.value);best=next;}
    return Math.max(...best.values());
  }
  function exhaustive(w,i=0,mask=0,net=0){if(i===w.qs.length)return net;return Math.max(...choices(w,mask,net,w.qs[i]).map(a=>exhaustive(w,i+1,a.mask,a.value)));}
  // All predictors see the identical causal history, after observing this query.
  const fresh=()=>({last:[-1000,-1000,-1000,-1000],seq:[]});
  function feature(h,k){
    const i=h.seq.length-1,age=i-h.last[k], recent=h.seq.slice(-8).filter(x=>x===k).length;
    const gap=age===0?0:age===1?1:age<=3?2:age<=7?3:4;
    const freq=recent===0?0:recent===1?1:recent<=3?2:3;
    const cur=h.seq[i], prev=h.seq[i-1], delta=(k-cur+4)%4;
    return `${gap}/${freq}/${delta}/${prev===cur?1:0}`;
  }
  function observe(h,q){h.last[q.key]=h.seq.length;h.seq.push(q.key);}
  const trainFamilies=["iid","cluster","alternate"], testFamilies=[...trainFamilies,"shift"];
  const H=3,trainRoots=240,testRoots=120;
  const counts=new Map();let priorN=0,priorY=0;
  for(let r=0;r<trainRoots;r++){
    const w=make(10000+r,trainFamilies[r%3]),h=fresh();
    for(let i=0;i<w.qs.length-H;i++){
      observe(h,w.qs[i]);
      for(let k=0;k<4;k++){
        const f=feature(h,k), y=w.qs.slice(i+1,i+1+H).some(q=>q.key===k)?1:0;
        const s=counts.get(f)||[0,0];s[0]++;s[1]+=y;counts.set(f,s);priorN++;priorY+=y;
      }
    }
  }
  const prior=priorY/priorN;
  function predict(h,k,policy){
    const age=h.seq.length-1-h.last[k];
    if(policy==="learned"){const s=counts.get(feature(h,k))||[0,0];return(s[1]+8*prior)/(s[0]+8);}
    if(policy==="recency")return age<100?0.8*Math.exp(-age/3):0;
    if(policy==="frequency"){const win=h.seq.slice(-8),p=win.filter(x=>x===k).length/win.length;return 1-Math.pow(1-p,H);}
    return 0;
  }
  const policies=["greedy","recency","frequency","learned"];
  function policyValue(w,p) {
    let mask=0,net=0;const h=fresh();
    for(let i=0;i<w.qs.length;i++){
      const q=w.qs[i];observe(h,q);let best=null;
      for(const a of choices(w,mask,net,q)){
        let value=a.value;
        if(p!=="greedy")for(let k=0;k<4;k++)if(has(a.mask,k))value+=Math.max(0,predict(h,k,p)*w.cert[k].setup-w.cert[k].rent);
        const rank=[value,a.value,size(a.mask),a.mask,a.use];
        if(!best||rank.some((v,j)=>v>best.rank[j]&&rank.slice(0,j).every((x,l)=>x===best.rank[l])))best={...a,rank};
      }
      if(!best)throw Error("no solvent action");mask=best.mask;net=best.value;
    }return net;
  }
  let exhaustiveChecks=0;
  for(let i=0;i<80;i++){const w=make(30000+i, testFamilies[i%4],4);if(offline(w)!==exhaustive(w))throw Error("DP mismatch");exhaustiveChecks++;}
  const groups={},rows=[];
  for(const family of testFamilies){
    const g={n:0,offline:0,values:Object.fromEntries(policies.map(p=>[p,0])),negative:Object.fromEntries(policies.map(p=>[p,0])),learnedWins:0,learnedLosses:0,brier:Object.fromEntries(policies.filter(p=>p!=="greedy").map(p=>[p,0])),predN:0};
    for(let r=0;r<testRoots;r++){
      const root=50000+testFamilies.indexOf(family)*1000+r,w=make(root,family),o=offline(w);
      const row={root,family,offline:o};g.n++;g.offline+=o;
      for(const p of policies){const v=policyValue(w,p);if(v>o)throw Error("oracle violation");g.values[p]+=v;g.negative[p]+=v<0?1:0;row[p]=v;}
      if(row.learned>row.greedy)g.learnedWins++;if(row.learned<row.greedy)g.learnedLosses++;
      const h=fresh();for(let i=0;i<w.qs.length-H;i++){observe(h,w.qs[i]);for(let k=0;k<4;k++){const y=w.qs.slice(i+1,i+1+H).some(q=>q.key===k)?1:0;for(const p of ["learned","recency","frequency"])g.brier[p]+=(predict(h,k,p)-y)**2;g.predN++;}}
      rows.push(row);
    }
    groups[family]=g;
  }
  return {schema:"NPC-05E-v1",config:{trainRoots,testRootsPerFamily:testRoots,queriesPerRoot:36,horizon:H,trainRootStart:10000,testRootStart:50000,trainFamilies,testFamilies,featureCells:counts.size,trainingLabels:priorN,prior},exhaustiveChecks,groups,rows};
}
console.log(JSON.stringify(run(),null,2));
