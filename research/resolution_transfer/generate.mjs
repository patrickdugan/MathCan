// MathCan MCR-01. Node.js, no dependencies.
// Run: node generate.mjs > raw_fixtures.jsonl
function generate() {
  const rows=[],counts={};
  function check(x,msg){if(!x)throw Error(msg)}
  function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const t=a%b;a=b;b=t}return a||1}
  function rat(n,d=1){check(d!==0,"zero denominator");if(d<0){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g]}
  function cmp(a,b){return a[0]*b[1]-b[0]*a[1]}
  function add(a,b){return rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
  function mid(a,b){const t=add(a,b);return rat(t[0],2*t[1])}
  function addRow(family,input,target,reason,evidence){
    counts[family]=(counts[family]||0)+1;
    rows.push({id:`MCR01-${family}-${String(counts[family]).padStart(3,"0")}`,family,task:"derive_and_certify",input,target,proof_hint:reason,evidence,provenance:"MathCan original synthetic fixture; inspired by public Resolution expositions, 2026-12-06",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false});
  }
  function value(e,s){return e[0]*s[0]+e[1]*(s[1]-s[0])}
  for(let i=0;i<32;i++){
    const a=2+i%8,b=2+Math.floor(i/8),c=1+i%3,d=1+Math.floor(i%6/3),exponents=[[a,0],[0,b],[c,d],[c+1,d+2]];
    const points=[[0,1],[1,1]];
    for(let j=0;j<exponents.length;j++)for(let k=j+1;k<exponents.length;k++){
      const [x,y]=exponents[j],[u,v]=exponents[k],den=(x-y)-(u-v);
      if(den!==0){const q=rat(v-y,den);if(cmp(q,[0,1])>0&&cmp(q,[1,1])<0&&!points.some(r=>cmp(r,q)===0))points.push(q)}
    }
    points.sort(cmp);
    const cells=[];
    for(let j=0;j<points.length-1;j++){
      const lo=points[j],hi=points[j+1],s=mid(lo,hi),vals=exponents.map(e=>value(e,s)),winner=vals.indexOf(Math.min(...vals));
      for(const t of [lo,hi])check(exponents.every(e=>value(exponents[winner],t)<=value(e,t)),"invalid endpoint certificate");
      cells.push({lo,hi,minimizer:winner});
    }
    for(let k=0;k<=64;k++){const s=rat(k,64),cover=cells.filter(cell=>cmp(cell.lo,s)<=0&&cmp(s,cell.hi)<=0);check(cover.length>0,"cover gap");for(const cell of cover)check(value(exponents[cell.minimizer],s)===Math.min(...exponents.map(e=>value(e,s))),"grid disagreement")}
    addRow("valuation_chambers",{exponents,weights:"(s,1-s), 0<=s<=1",index_base:0},{cells},"Pairwise affine intersections partition the interval. Endpoint domination implies domination throughout each cell.","exact rational endpoint checks and 65-point replay");
  }
  function binom(n,k){let c=1;for(let j=1;j<=k;j++)c=c*(n-j+1)/j;check(Number.isInteger(c),"binomial noninteger");return c}
  for(const p of [2,3,5,7])for(let j=0;j<8;j++){
    const n=p+j;let ref=[1];for(let t=0;t<n;t++){const next=Array(ref.length+1).fill(0);for(let k=0;k<ref.length;k++){next[k]=(next[k]+ref[k])%p;next[k+1]=(next[k+1]+ref[k])%p}ref=next}
    const coeff=Array.from({length:n+1},(_,k)=>binom(n,k)%p);
    check(coeff.every((x,k)=>x===ref[k]),"Hasse expansion mismatch");
    addRow("hasse_translation",{p,n,polynomial:"x^n",translation:"x+t"},{coefficients:coeff,meaning:"coefficient of x^(n-k)*t^k at index k",first_nonzero_positive_order:coeff.findIndex((x,k)=>k>0&&x!==0)},"Expand via the binomial theorem modulo p; higher Hasse coefficients can survive when the ordinary derivative vanishes.","independent repeated modular polynomial multiplication");
  }
  function val(p,n){if(n===0)return "infinity";let k=0;while(n%p===0){n/=p;k++}return k}
  for(const p of [2,3,5,7])for(let j=0;j<8;j++){
    const k=j%3,a=p**k*(1+p),b=j===0?-a:j%2===1?p**(k+1)*(1+2*p):-a+p**(k+1+j%3);
    const va=val(p,a),vb=val(p,b),vs=val(p,a+b),expected=j===0?"infinity":j%2===1?k:k+1+j%3;
    check(va===k&&vb===(j%2===1?k+1:k)&&vs===expected,"valuation mismatch");
    addRow("padic_cancellation",{p,a,b},{va,vb,vsum:vs,minimum:Math.min(va,vb),strict_cancellation:vs==="infinity"||vs>Math.min(va,vb)},"Factor the smaller power of p; equal orders require examining the remaining unit sum.","exact integer divisibility and constructed independent exponent formula");
  }
  for(let i=0;i<32;i++){
    const m=2+i%8,n=2+Math.floor(i/8),k=1+i%3,q=Math.min(m,k*n),exponents=[[m-q,0],[k*n-q,n]],coefficients=[1,-1];
    for(let x=-3;x<=3;x++)for(let u=-3;u<=3;u++)check(x**m-(x**k*u)**n===x**q*(x**(m-q)-x**(k*n-q)*u**n),"chart factor identity");
    addRow("monomial_chart",{m,n,k,polynomial:"x^m-y^n",substitution:"y=x^k*u"},{exceptional_exponent:q,residual_exponents:exponents,coefficients},"Substitute termwise and divide by the largest common power of x. For an actual blowup strict transform, justify saturation separately; k>1 is an iterated chart substitution.","symbolic exponent arithmetic and 49 integer point identities");
  }
  for(let i=0;i<32;i++){
    const a=[1+i%8,1+Math.floor(i/8)],b=[i%3,(i+1)%3],thresholds=a.map((x,j)=>rat(b[j]+1,2*x)),threshold=thresholds.reduce((r,t)=>cmp(r,t)<=0?r:t);
    const mult=thresholds.filter(t=>cmp(t,threshold)===0).length;
    const passes=s=>a.every((x,j)=>(b[j]+1)*s[1]>2*x*s[0]);
    check(passes(mid([0,1],threshold))&&!passes(threshold)&&!passes(add(threshold,[1,100])),"integrability gate");
    addRow("monomial_integrability",{loss_exponents:a,weight_exponents:b,loss:"product x_j^(2*a_j)",measure:"product x_j^b_j dx_j on (0,1]^2"},{threshold,pole_multiplicity:mult,integrable_iff:"s < threshold for integral of loss^(-s)"},"Separate the integral into one-dimensional power integrals. A factor has a simple pole at its critical exponent.","exact rational threshold, strict boundary, and pole-count arithmetic; analytic proof is separate");
  }
  for(let mask=0;mask<32;mask++){
    const edgeParity=Array.from({length:5},(_,j)=>(mask>>j)&1),solutions=[];
    for(let state=0;state<32;state++){const bits=Array.from({length:5},(_,j)=>(state>>j)&1);if(edgeParity.every((e,j)=>(bits[j]^bits[(j+1)%5])===e))solutions.push(bits)}
    const parity=edgeParity.reduce((r,b)=>r^b,0);
    check(solutions.length===(parity===0?2:0),"cycle gluing parity");
    addRow("finite_gluing",{cycle_vertices:5,edgeParity,relation:"x_j XOR x_(j+1 mod 5) = edgeParity[j]"},{local_satisfiable:true,global_satisfiable:parity===0,global_solutions:solutions,obstruction:parity},"Choose a starting bit, transport around the cycle, and require the returned bit to equal the starting bit.","exhaustive 32 global assignments compared with cycle XOR formula");
  }
  check(rows.length===192&&new Set(rows.map(x=>x.id)).size===192,"record count");
  return {rows,counts};
}
const result=generate();
for (const row of result.rows) console.log(JSON.stringify(row));
console.error(JSON.stringify(result.counts));
