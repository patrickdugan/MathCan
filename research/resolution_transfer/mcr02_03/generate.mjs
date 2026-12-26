// MCR-02/03 exact deterministic generator, Node.js >=18, no dependencies.
// node generate.mjs > raw_fixtures.jsonl ; stats are written to stderr.
function generate(){
  const rows=[],stats={chambers:{},polynomial:{},assertions:0,grid_points:0,vertex_bases:0,chart_replays:0};
  function ok(v,m){stats.assertions++;if(!v)throw new Error(m)}
  const abs=n=>n<0n?-n:n;
  function gcd(a,b){a=abs(a);b=abs(b);while(b){const t=a%b;a=b;b=t}return a||1n}
  function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw new Error("zero divisor");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g]}
  const plus=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>plus(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],fmt=a=>a[1]===1n?String(a[0]):`${a[0]}/${a[1]}`;
  const sum=xs=>xs.reduce(plus,Q(0));
  const dot=(r,v)=>sum(r.map((a,j)=>mul(Q(a),v[j])));
  function* combos(n,k,start=0,acc=[]){if(k===0){yield acc;return}for(let i=start;i<=n-k;i++)yield* combos(n,k-1,i+1,[...acc,i])}
  function* compositions(n,d){if(d===1){yield [n];return}for(let i=0;i<=n;i++)for(const tail of compositions(n-i,d-1))yield [i,...tail]}
  function solve(A,b){const n=A.length,M=A.map((r,i)=>[...r.map(x=>Q(x)),Q(b[i])]);for(let j=0;j<n;j++){let k=j;while(k<n&&!M[k][j][0])k++;if(k===n)return null;[M[j],M[k]]=[M[k],M[j]];const p=M[j][j];M[j]=M[j].map(x=>div(x,p));for(let i=0;i<n;i++)if(i!==j){const a=M[i][j];M[i]=M[i].map((x,k)=>sub(x,mul(a,M[j][k])));}}return M.map(r=>r[n])}
  function determinant(A){const n=A.length;if(n===1)return BigInt(A[0][0]);let r=0n;for(let j=0;j<n;j++){const minor=A.slice(1).map(row=>row.filter((_,k)=>k!==j));r+=(j%2?-1n:1n)*BigInt(A[0][j])*determinant(minor)}return r}
  function cramer(A,b){const det=determinant(A);if(!det)return null;return A[0].map((_,j)=>Q(determinant(A.map((r,i)=>r.map((x,k)=>k===j?b[i]:x))),det))}
  const key=v=>v.map(fmt).join(",");
  function constraints(E,i,d){return [...Array.from({length:d},(_,j)=>Array.from({length:d},(_,k)=>Number(j===k))),...E.map(f=>f.map((x,k)=>x-E[i][k]))]}
  function chamber(E,i,d){
    const H=constraints(E,i,d),verts=new Map(),cram=new Set(),b=[1,...Array(d-1).fill(0)];
    for(const ix of combos(H.length,d-1)){
      const A=[Array(d).fill(1),...ix.map(j=>H[j])],v=solve(A,b),c=cramer(A,b);stats.vertex_bases++;
      ok((v===null)===(c===null),"rank disagreement");if(!v)continue;
      ok(key(v)===key(c),"Cramer/Gauss disagreement");
      if(H.every(h=>dot(h,v)[0]>=0n))verts.set(key(v),v);
      // Independent integer sign evaluation of the Cramer solution, with a positive common denominator.
      const D=c.reduce((a,q)=>a*q[1],1n),n=c.map(q=>q[0]*(D/q[1]));
      if(H.every(h=>h.reduce((s,x,j)=>s+BigInt(x)*n[j],0n)>=0n))cram.add(key(c));
    }
    ok(verts.size===cram.size&&[...verts.keys()].every(k=>cram.has(k)),"vertex-set disagreement");
    for(const v of verts.values()){ok(cmp(sum(v),Q(1))===0n,"simplex normalization");ok(v.every(x=>x[0]>=0n),"simplex sign");ok(H.every(h=>dot(h,v)[0]>=0n),"vertex feasibility")}
    return {minimizer:i,halfspaces:H,vertices:[...verts.keys()].sort().map(x=>x.split(",")),empty:verts.size===0};
  }
  let seed=0x4d435230;
  function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>16)%n}
  function record(id,family,input,target,proof_hint,evidence){rows.push({id,family,input,target,proof_hint,evidence,provenance:"MathCan original synthetic MCR-02/03; resolution-inspired; not extracted from upstream Lean",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false})}
  for(const d of [2,3,4]){
    const s=stats.chambers[d]={fixtures:0,empty:0,nonempty:0,vertices:0,tie_grid_points:0,duplicate_support_cases:0,lower_dimensional:0,distinct_supports:0};
    const supports=new Set();
    for(let i=0;i<24;i++){
      let E=Array.from({length:4+i%3},()=>Array.from({length:d},()=>rnd(8)));
      if(i===0)E=[Array(d).fill(0),Array(d).fill(2),...Array.from({length:d},(_,j)=>Array.from({length:d},(_,k)=>Number(j===k)))];
      if(i===1)E=[...Array.from({length:d},(_,j)=>Array.from({length:d},(_,k)=>Number(j===k)*2)),Array(d).fill(1)];
      if(i===2)E=[Array(d).fill(1),Array(d).fill(1),Array(d).fill(2),Array.from({length:d},(_,j)=>j)];
      if(i===3){const e=Array.from({length:d},(_,k)=>Number(k===0)),f=Array.from({length:d},(_,k)=>Number(k===1));E=[e.map(x=>2*x),f.map(x=>2*x),e.map((x,k)=>x+f[k]),Array(d).fill(5)];}
      if(new Set(E.map(e=>e.join(","))).size<E.length)s.duplicate_support_cases++;
      supports.add(E.map(e=>e.join(",")).sort().join(";"));
      s.distinct_supports=supports.size;
      const C=E.map((_,j)=>chamber(E,j,d));
      s.fixtures++;for(const c of C){if(c.empty)s.empty++;else {s.nonempty++;
        // A chamber is full dimensional in the simplex iff every nonzero
        // constraint that is not identically zero is strict at some vertex.
        // Averaging all vertices then gives a point strict on all such rows.
        const parse=t=>Q(...t.split("/").map(BigInt));
        const V=c.vertices.map(v=>v.map(parse));
        if(c.halfspaces.some(h=>h.some(x=>x!==0)&&V.every(v=>dot(h,v)[0]===0n)))s.lower_dimensional++;
      }s.vertices+=c.vertices.length}
      if(i===3){ok(!C[2].empty,"missing equality-only minimizer");ok(C[2].vertices.every(v=>v[0]===v[1]),"equality-only certificate");}
      for(const w of compositions(8,d)){
        const vals=E.map(e=>e.reduce((a,x,j)=>a+x*w[j],0)),mn=Math.min(...vals),expected=vals.map((v,j)=>v===mn?j:-1).filter(j=>j!==-1);
        const actual=C.filter(c=>c.halfspaces.every(h=>h.reduce((a,x,j)=>a+x*w[j],0)>=0)).map(c=>c.minimizer);
        ok(actual.join(",")===expected.join(","),"grid coverage or tie failure");ok(actual.every(j=>!C[j].empty),"empty-cell contradiction");
        stats.grid_points++;if(actual.length>1)s.tie_grid_points++;
      }
      record(`MCR02-D${d}-${String(i+1).padStart(3,"0")}`,"rational_valuation_chambers",{dimension:d,exponents:E,simplex:"nonnegative weights summing to 1",halfspace_convention:"h dot w >= 0; sum w = 1",index_base:0},{chambers:C},"Enumerate active constraint bases of rank d with the simplex equality; exact feasible intersections are all vertices. Boundedness gives the convex-hull representation. Minimum attained at some exponent proves the cover; all ties must be preserved.","exact rational Gaussian elimination and independent Cramer determinants; complete active-basis enumeration; exact grid replay");
    }
  }
  ok(Object.values(stats.chambers).every(s=>s.distinct_supports===24&&s.lower_dimensional>0),"diversity and lower-dimensional fixtures");
  function power(x,n){return Q(x[0]**BigInt(n),x[1]**BigInt(n))}
  for(const mode of ["sum","difference_squared"]){
    const s=stats.polynomial[mode]={fixtures:0,radial:0,angular:0,tied:0,simple:0,double:0};
    for(let a=1;a<=8;a++)for(let b=1;b<=8;b++){
      const r=(a+b)%4===0?1:0,t=(a*3+b)%5===0?1:0;
      const B=b*(r+1)+a*(t+1),rad=Q(B,2*a*b),ang=Q(1,2),lambda=mode==="sum"||cmp(rad,ang)<=0n?rad:ang;
      const kind=mode==="sum"||cmp(rad,ang)<0n?"radial":cmp(rad,ang)>0n?"angular":"tied",order=kind==="tied"?2:1;
      const positiveSum=mode==="sum";
      function loss(x,y){const X=power(x,a),Y=power(y,b);return positiveSum?plus(mul(X,X),mul(Y,Y)):power(sub(X,Y),2)}
      function unit(v,n){return positiveSum?plus(Q(1),power(v,2*n)):power(sub(Q(1),power(v,n)),2)}
      for(const u of [Q(1,5),Q(2,3),Q(1)])for(const v of [Q(1,7),Q(1,2),Q(4,5),Q(1)]){
        const X=power(u,b),Y=power(u,a),radial=power(u,2*a*b);
        ok(cmp(loss(X,mul(Y,v)),mul(radial,unit(v,b)))===0n,"chart 1 polynomial identity");
        ok(cmp(loss(mul(X,v),Y),mul(radial,unit(v,a)))===0n,"chart 2 polynomial identity");
        for(const n of [a,b]){
          const z=sub(Q(1),power(v,n)),one=sub(Q(1),v);
          ok(cmp(z,one)>=0n&&cmp(z,mul(Q(n),one))<=0n,"angular comparison");
        }
        ok(cmp(mul(mul(power(X,r),power(mul(Y,v),t)),mul(Q(b),power(u,a+b-1))),mul(mul(Q(b),power(u,B-1)),power(v,t)))===0n,"chart 1 density");
        ok(cmp(mul(mul(power(mul(X,v),r),power(Y,t)),mul(Q(a),power(u,a+b-1))),mul(mul(Q(a),power(u,B-1)),power(v,r)))===0n,"chart 2 density");
        stats.chart_replays+=2;
      }
      const conv=z=>cmp(Q(B),mul(Q(2*a*b),z))>0n&&(positiveSum||cmp(Q(1),mul(Q(2),z))>0n);
      ok(conv(div(lambda,Q(2)))&&!conv(lambda)&&!conv(plus(lambda,Q(1,100))),"integrability threshold");
      s.fixtures++;s[kind]++;s[order===1?"simple":"double"]++;
      record(`MCR03-${mode}-${a}-${b}`,"weighted_polynomial_zeta",{a,b,r,t,loss:positiveSum?"x^(2a)+y^(2b)":"(x^a-y^b)^2",measure:"x^r*y^t dx dy on (0,1)^2",zeta:"integral K^(-s) dmu; real s"},{radial_exponent:B,radial_threshold:fmt(rad),angular_threshold:positiveSum?"infinity":fmt(ang),threshold:fmt(lambda),leading_real_divergence_order:order,limiting_region:kind,chart1:{x:"u^b",y:"u^a*v",jacobian_coefficient:b,jacobian_u_power:a+b-1,angular_weight:t},chart2:{x:"u^b*v",y:"u^a",jacobian_coefficient:a,jacobian_u_power:a+b-1,angular_weight:r}},"Split into x^a >= y^b and its complement. Both charts factor the loss and density. Radial convergence is B-2ab*s>0. In difference mode, 1-v <= 1-v^n <= n(1-v), giving angular convergence 2s<1. Positive sector integrals add; simultaneous critical factors yield order two.","exact rational polynomial/density replays and endpoint comparison; written analytic proof required");
    }
  }
  ok(rows.length===200&&new Set(rows.map(x=>x.id)).size===200,"corpus count");
  return {rows,stats};
}
const result=generate();
for(const row of result.rows) console.log(JSON.stringify(row));
console.error(JSON.stringify(result.stats,null,2));
