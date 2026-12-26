// Independent proof checker for ALPOGE-41. No calls to Python search.
function makeChecker() {
  const limits={digits:4096,terms:64,multiplicity:64,pieces:4096,exactBits:65536,precision:2048,queries:20000};
  const reject=(why)=>{throw new Error(why)};
  const insist=(ok,why)=>{if(!ok)reject(why)};
  function integer(s) {
    insist(typeof s==="string"&&s.length<=limits.digits&&/^(0|-?[1-9][0-9]*)$/.test(s),"noncanonical integer");
    return BigInt(s);
  }
  function nat(s) {const x=integer(s);insist(x>=0n,"negative index");return x}
  function sign(x){return x<0n?-1:x>0n?1:0}
  function readSign(s){insist(s===-1||s===0||s===1,"bad sign");return s}
  function abs(x){return x<0n?-x:x}
  function bits(x){return abs(x).toString(2).length}
  function max(a,b){return a>b?a:b}
  function keys(x,expected){
    insist(x!==null&&typeof x==="object"&&!Array.isArray(x)&&Object.keys(x).sort().join(",")===expected.slice().sort().join(","),"unexpected object fields");
  }
  function trim(p){while(p.length&&p[p.length-1]===0n)p.pop();return p}
  function add(p,q,c=1n){return trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]??0n)+c*(q[i]??0n)))}
  function mulLinear(p,a,b){const q=Array(p.length+1).fill(0n);for(let i=0;i<p.length;i++){q[i]+=b*p[i];q[i+1]+=a*p[i]}return trim(q)}
  function affine(p,a,b){let q=[];for(let i=p.length-1;i>=0;i--)q=add(mulLinear(q,a,b),[p[i]]);return q}
  function val(p,n){let x=0n;for(let i=p.length-1;i>=0;i--)x=x*n+p[i];return x}
  function mulcount(g){return g.reduce((n,[_b,p])=>n+p.length,0)}
  function lanePair(terms){
    insist(Array.isArray(terms)&&terms.length<=limits.terms,"term cap");
    const maps=[new Map(),new Map()];
    for(const t of terms){
      insist(Array.isArray(t)&&t.length===2&&Array.isArray(t[1])&&t[1].length<=limits.multiplicity,"malformed term");
      const r=integer(t[0]),p=trim(t[1].map(integer));insist(r!==0n,"zero base");
      for(let j=0;j<2;j++){const b=r*r;const c=affine(p,2n,BigInt(j)).map(x=>j?x*r:x);maps[j].set(b,add(maps[j].get(b)??[],c))}
    }
    return maps.map(m=>{const g=[...m].filter(([_b,p])=>p.length).sort(([a],[b])=>a<b?-1:a>b?1:0);insist(mulcount(g)<=limits.multiplicity,"multiplicity cap");return g});
  }
  function difference(g){
    const B=g[g.length-1][0];
    const d=g.map(([b,p])=>[b,add(affine(p,1n,1n).map(c=>b*c),p,-B)]).filter(([_b,p])=>p.length);
    insist(mulcount(d)===mulcount(g)-1,"bad difference multiplicity");return d;
  }
  function params(g){
    const [B,p]=g[g.length-1],L=abs(p[p.length-1]),d=p.length-1;
    const lower=p.slice(0,-1).reduce((s,x)=>s+abs(x),0n);
    const h=max(1n,(2n*lower+L-1n)/L);
    if(g.length===1)return {h,L,t:0n,e:0n,S:0n};
    const b=g[g.length-2][0],t=(B-1n)/(B-b);
    const e=BigInt(Math.max(0,...g.slice(0,-1).map(([_b,q])=>q.length-1-d)));
    const S=g.slice(0,-1).reduce((s,[_b,q])=>s+q.reduce((z,c)=>z+abs(c),0n),0n);
    return {h,L,t,e,S};
  }
  function dominates({L,t,e,S},m){
    if(m<max(1n,2n*e))return false;
    const C=2n*S*(t*(m+1n))**e;
    const a=BigInt(bits(L))+m,b=BigInt(bits(C));
    return a>b||(a===b&&(L<<m)>C);
  }
  function tail(g,t){
    keys(t,["start","sign","m"]);
    const N=nat(t.start),s=readSign(t.sign),m=nat(t.m);
    if(!g.length){insist(N===0n&&m===0n&&s===0,"forged zero tail");return [N,null,s]}
    const v=params(g);
    insist(s===sign(g[g.length-1][1].at(-1)),"wrong tail sign");
    if(v.t===0n)insist(m===0n&&N===v.h,"bad single-base tail");
    else insist(N===max(v.h,v.t*m)&&dominates(v,m),"bad dominance witness");
    return [N,null,s];
  }
  function power(b,B,k,w){
    const S=1n<<BigInt(w);
    if(b===B||k===0n)return [S,S];
    let l=b*S/B,u=(b*S+B-1n)/B,L=S,U=S;
    while(k){if(k&1n){L=L*l/S;U=(U*u+S-1n)/S}k>>=1n;if(k){l=l*l/S;u=(u*u+S-1n)/S}}
    return [L,U];
  }
  function evalSign(g,k,stats){
    insist(++stats.queries<=limits.queries,"query cap");
    const a=g.map(([b,p])=>[b,val(p,k)]).filter(([_b,c])=>c!==0n);
    if(!a.length||a.every(([_b,c])=>c>0n)||a.every(([_b,c])=>c<0n)){stats.same++;return a.length?sign(a[0][1]):0}
    let bound=0n;for(const [b,c] of a)bound=max(bound,BigInt(bits(c))+k*BigInt(bits(b)));
    if(bound+BigInt(bits(BigInt(a.length)))<=BigInt(limits.exactBits)){stats.exact++;return sign(a.reduce((s,[b,c])=>s+c*b**k,0n))}
    const B=a.at(-1)[0];let lo=0n,hi=0n;
    for(const [b,c] of a){const [l,u]=power(b,B,k,limits.precision);lo+=c*(c>0n?l:u);hi+=c*(c>0n?u:l)}
    stats.interval++;
    if(lo>0n)return 1;
    if(hi<0n)return -1;
    if(lo===0n&&hi===0n)return 0;
    reject("sign unresolved at precision cap");
  }
  function merge(out,a,b,s){
    if(out.length&&out.at(-1)[2]===s){insist(out.at(-1)[1]!==null&&out.at(-1)[1]+1n===a,"merge gap");out.at(-1)[1]=b}
    else out.push([a,b,s]);
  }
  function node(g,p,stats) {
    keys(p,["tail","pieces","child"]);
    stats.nodes++;
    const T=tail(g,p.tail),N=T[0];
    insist(Array.isArray(p.pieces)&&p.pieces.length<=limits.pieces,"piece cap");
    let cursor=0n;
    const pieces=p.pieces.map(x=>{
      insist(Array.isArray(x)&&x.length===3,"bad piece");
      const a=nat(x[0]),b=nat(x[1]),s=readSign(x[2]);
      insist(a===cursor&&a<=b&&b<N,"gap, overlap or out of range");
      cursor=b+1n;
      return [a,b,s]
    });
    insist(cursor===N,"incomplete prefix");
    const multi=pieces.some(([a,b])=>a<b);
    let child=[];
    if(multi){insist(g.length>0&&p.child!==null,"missing child");child=node(difference(g),p.child,stats)}
    else insist(p.child===null,"unexpected child");
    const out=[];
    for(const [a,b,s] of pieces){
      stats.pieces++;
      if(a===b)insist(evalSign(g,a,stats)===s,"singleton sign mismatch");
      else {
        // Find a certified child run covering every edge a,...,b-1.
        const d=child.find(([l,r])=>l<=a&&(r===null||r>=b-1n));
        insist(d!==undefined,"child does not cover all edges");
        const direction=d[2]<0?-1:1;
        const target=direction*s;
        if(target<=0)insist(evalSign(g,b,stats)===s,"right endpoint mismatch");
        if(target>=0)insist(evalSign(g,a,stats)===s,"left endpoint mismatch");
      }
      merge(out,a,b,s);
    }
    merge(out,...T);return out
  }
  function verify(terms,proof){
    keys(proof,["schema","lanes"]);
    insist(proof.schema==="alpoge41-trace-v1"&&Array.isArray(proof.lanes)&&proof.lanes.length===2,"schema or lane count");
    const stats={nodes:0,pieces:0,queries:0,same:0,exact:0,interval:0};
    const g=lanePair(terms);
    const out=g.map((x,j)=>node(x,proof.lanes[j],stats));
    const runs=out.map(l=>l.map(([a,b,s])=>[a.toString(),b===null?null:b.toString(),s]));
    return {runs,has_zero:out.some(l=>l.some(x=>x[2]===0)),nonnegative:out.every(l=>l.every(x=>x[2]>=0)),ultimately_nonnegative:out.every(l=>l.at(-1)[2]>=0),stats};
  }
  // Helpers are exposed for deterministic self-test generation only.
  return {verify,lanePair,difference,params,dominates,tail,power,sign,val,limits};
}
function selfTest(makeChecker) {
  const C=makeChecker(), counts={small:0,direct_signs:0,huge:0,mutations:0,interval_enclosures:0,queries:0,nodes:0};
  const {lanePair,difference,params,dominates,sign,val}=C;
  const str=String;
  function mkTail(g){
    if(!g.length)return {start:"0",sign:0,m:"0"};
    const v=params(g);let m=0n,N=v.h;
    if(v.t){m=v.e*2n>1n?v.e*2n:1n;while(!dominates(v,m))m++;N=N>v.t*m?N:v.t*m}
    return {start:str(N),sign:sign(g.at(-1)[1].at(-1)),m:str(m)};
  }
  function brute(g,k){return sign(g.reduce((z,[b,p])=>z+val(p,k)*b**k,0n))}
  function bruteNode(g){
    const tail=mkTail(g),N=BigInt(tail.start);
    if(N>1024n)throw Error("fixture cap");
    // Group adjacent equal signs with equal child edge signs; do not trust the checker for generation.
    const childG=g.length?difference(g):[];
    const pieces=[];
    for(let k=0n;k<N;k++){
      const s=brute(g,k),d=brute(childG,k);
      const prev=pieces.at(-1);
      if(prev&&prev[2]===s&&prev[3]===d)prev[1]=str(k);
      else pieces.push([str(k),str(k),s,d])
    }
    const multi=pieces.some(([a,b])=>a!==b);
    return {tail,pieces:pieces.map(x=>x.slice(0,3)),child:multi?bruteNode(childG):null};
  }
  function checkSmall(terms){
    const gs=lanePair(terms), proof={schema:"alpoge41-trace-v1",lanes:gs.map(bruteNode)};
    const out=C.verify(terms,proof);counts.small++;counts.queries+=out.stats.queries;counts.nodes+=out.stats.nodes;
    for(let n=0;n<32;n++){
      const nn=BigInt(n);
      const expected=sign(terms.reduce((z,[r,p])=>z+BigInt(r)**nn*p.reduce((t,c,i)=>t+BigInt(c)*nn**BigInt(i),0n),0n));
      const got=out.runs[n%2].find(([a,b])=>BigInt(a)<=nn/2n&&(b===null||BigInt(b)>=nn/2n))[2];
      if(expected!==got)throw Error("direct oracle mismatch");
      counts.direct_signs++;
    }
    return {proof,out};
  }
  for(const r of [-3,-2,-1,1,2,3])for(const s of [-3,-2,-1,1,2,3])for(const a of [-1,0,1])for(const b of [-1,0,1]){
    checkSmall([[str(r),[str(a),"1"]],[str(s),[str(b),"-1"]]]);
  }
  checkSmall([]);
  const crossings=[
    [20,"726818"],[40,"762123384787"],[80,"837963523372001241319909"],
    [160,"1013035739299659071135698605846798551586536899367"],
    [512,"9293584264128987901384440660653081117630633404975079641076009770578364573633075645167623918067512986930843040596952636663673675798576024949780480621393958"]
  ];
  let largest;
  for(const [i,nstr] of crossings){
    const b=1n<<BigInt(i),n=BigInt(nstr),terms=[[str(b+1n),["1"]],[str(b),["-2"]]];
    const gs=lanePair(terms),proof={schema:"alpoge41-trace-v1",lanes:gs.map((g,j)=>{
      const tail=mkTail(g),N=BigInt(tail.start),k=(n-BigInt(j)+1n)/2n;
      if(!(k>0n&&k<N))throw Error("crossing not in finite prefix");
      return {tail,pieces:[["0",str(k-1n),-1],[str(k),str(N-1n),1]],child:bruteNode(difference(g))};
    })};
    const out=C.verify(terms,proof);
    for(let j=0;j<2;j++){const k=(n-BigInt(j)+1n)/2n;if(JSON.stringify(out.runs[j])!==JSON.stringify([["0",str(k-1n),-1],[str(k),null,1]]))throw Error("crossing mismatch")}
    counts.huge++;counts.queries+=out.stats.queries;counts.nodes+=out.stats.nodes;
    largest={terms,proof,out};
    for(const mutate of [
      p=>{p.lanes[0].pieces[0][1]=str(BigInt(p.lanes[0].pieces[0][1])+1n)},
      p=>{p.lanes[0].pieces[1][0]=str(BigInt(p.lanes[0].pieces[1][0])+1n)},
      p=>{const a=p.lanes[0].pieces;const k=BigInt(a[1][0]);a[0][1]=str(k);a[1][0]=str(k+1n)},
      p=>{p.lanes[0].pieces[0][2]=0},
      p=>{p.lanes[0].child=null},
      p=>{p.lanes[0].child.tail.sign=-1},
      p=>{p.lanes[0].tail.m="0"},
      p=>{p.lanes[0].tail.start="01"},
      p=>{p.lanes[0].pieces.pop()},
      p=>{p.lanes.pop()}
    ]){
      const bad=JSON.parse(JSON.stringify(proof));mutate(bad);
      let rejected=false;try{C.verify(terms,bad)}catch(_){rejected=true}
      if(!rejected)throw Error("accepted mutated proof");counts.mutations++;
    }
    let rejected=false;try{C.verify([[str(b+1n),["1"]],[str(b),["-3"]]],proof)}catch(_){rejected=true}
    if(!rejected)throw Error("accepted wrong input");counts.mutations++;
  }
  for(let B=1n;B<=8n;B++)for(let b=1n;b<=B;b++)for(let k=0n;k<=16n;k++)for(const w of [1,3,8,16]){
    const [l,u]=C.power(b,B,k,w),S=1n<<BigInt(w);
    if(!(l>=0n&&l<=u&&u<=S&&l*B**k<=S*b**k&&S*b**k<=u*B**k))throw Error("enclosure violation");
    counts.interval_enclosures++;
  }
  return {schema:"alpoge41-trace-checker-replay-v1",counts,largest_crossing:crossings.at(-1)[1],largest_proof_bytes:JSON.stringify(largest.proof).length,largest_stats:largest.out.stats,scope:"independent JS checker; finite prefix and dominance tail; no Lean certification"};
}
export {makeChecker,selfTest};
