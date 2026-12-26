// Node >=18, no dependencies. JSONL stdout; exact replay receipt stderr.
function generate(){
 const rows=[],stats={assertions:0,ranking:{fixtures:0,feasible:0,plateau_cycle:0,primary_increase:0,spurious_visible_cycles:0,exhaustive_graphs:0,exhaustive_feasible:0,exhaustive_plateau_cycle:0,exhaustive_primary_increase:0},newton:{fixtures:0,by_dimension:{},lp_bases:0,chamber_bases:0,nonempty_full_chambers:0,critical_orders:{}}};
 const ok=(v,msg)=>{stats.assertions++;if(!v)throw Error(msg)};
 let seed=0x7a1b9c2d;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n}
 function rec(id,family,input,target,proof_hint,evidence){rows.push({id,family,input,target,proof_hint,evidence,provenance:"MathCan original synthetic MCR-07/08; Resolution-inspired",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false})}
 function analyze(p,E){
   const n=p.length,plateau=E.filter(([a,b])=>p[a]===p[b]),inc=E.find(([a,b])=>p[a]<p[b])||null;
   function reach(edges){const R=Array.from({length:n},()=>Array(n).fill(false));for(const [a,b] of edges)R[a][b]=true;for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(R[i][k]&&R[k][j])R[i][j]=true;return R}
   const cyc=reach(plateau).some((r,i)=>r[i]);
   let q=Array(n).fill(0);
   for(let k=0;k<n;k++){const next=q.slice();for(const [a,b] of plateau)next[a]=Math.max(next[a],1+q[b]);q=next}
   ok(cyc===q.some(x=>x>=n),"closure/walk cycle disagreement");
   if(inc)return {status:"primary_increase",edge:inc,terminates:!reach(E).some((r,i)=>r[i])};
   if(cyc){
     const path=(start,here,seen)=>{for(const [a,b] of plateau)if(a===here){if(b===start)return [...seen,start];if(!seen.includes(b)){const r=path(start,b,[...seen,b]);if(r)return r}}return null};
     let witness=null;for(let i=0;i<n&&!witness;i++)witness=path(i,i,[i]);
     ok(witness&&witness[0]===witness.at(-1)&&witness.slice(1).every((b,j)=>plateau.some(([u,v])=>u===witness[j]&&v===b)),"invalid cycle witness");
     return {status:"plateau_cycle",cycle:witness,terminates:false};
   }
   const M=1+Math.max(...q),R=p.map((a,i)=>M*a+q[i]);
   ok(E.every(([a,b])=>R[a]>R[b]),"scalar rank");ok(plateau.every(([a,b])=>q[a]>=q[b]+1),"plateau inequalities");
   const longest=(a,edges)=>{let best=[a];for(const [u,v] of edges)if(u===a){const cand=[a,...longest(v,edges)];if(cand.length>best.length)best=cand}return best};
   const paths=p.map((_,a)=>longest(a,plateau));
   ok(paths.every((path,i)=>path.length-1===q[i]),"minimal rank disagreement");
   const global=p.map((_,a)=>longest(a,E).length-1),levelHeights={};
   for(let i=0;i<n;i++)levelHeights[p[i]]=Math.max(levelHeights[p[i]]||0,q[i]);
   const bound=Object.values(levelHeights).reduce((s,h)=>s+h+1,0)-1;
   ok(global.every((h,i)=>h<=R[i]&&h<=bound),"path bound");
   return {status:"feasible",q,M,R,plateau_longest_paths:paths,global_longest_paths:global,level_height_bound:bound,terminates:true};
 }
 for(const p of [[0,0,0],[1,1,0],[2,1,0]])for(let mask=0;mask<512;mask++){const E=[];for(let i=0;i<9;i++)if(mask&(1<<i))E.push([Math.floor(i/3),i%3]);const a=analyze(p,E);stats.ranking.exhaustive_graphs++;stats.ranking["exhaustive_"+a.status]++}
 function visibleCycle(v,E){
   const n=1+Math.max(...v),R=Array.from({length:n},()=>Array(n).fill(false));for(const [a,b] of E)R[v[a]][v[b]]=true;
   for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(R[i][k]&&R[k][j])R[i][j]=true;
   return R.some((r,i)=>r[i]);
 }
 for(let mode=0;mode<3;mode++)for(let t=0;t<24;t++){
   const n=4+t%5,p=Array.from({length:n},(_,i)=>Math.floor((n-1)/2)-Math.floor(i/2)),edgeMap=new Map();
   const edge=(a,b)=>edgeMap.set(a*n+b,[a,b]);
   for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(rnd(4)===0)edge(a,b);
   edge(0,1);edge(1,2);
   if(mode===1)edge(1,0);
   if(mode===2){if(t%2===0)edge(n-1,0);else{for(const [k,[a,b]] of edgeMap)if(a===n-1||b===n-1)edgeMap.delete(k);edge(n-1,0)}}
   const E=[...edgeMap.values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1]),obs=Array.from({length:n},(_,i)=>i%Math.max(2,n-2));obs[2]=obs[0];obs[1]=1;
   const a=analyze(p,E);ok(a.status===["feasible","plateau_cycle","primary_increase"][mode],"wrong fixture cohort");
   const vc=visibleCycle(obs,E);if(a.terminates&&vc)stats.ranking.spurious_visible_cycles++;
   if(mode===0)ok(vc,"visible quotient cycle missing");
   if(mode===2&&t%2===1)ok(a.terminates,"terminating primary-increase control");
   stats.ranking.fixtures++;stats.ranking[a.status]++;
   rec(`MCR07-${mode}-${t+1}`,"auxiliary_plateau_rank",{primary:p,edges:E,visible_observations:obs,index_base:0},{...a,visible_quotient_has_cycle:vc},"Primary rank must be nonincreasing. Check cycles inside equal-primary fibers. Longest plateau paths are the minimal secondary rank. Encode lexicographic rank with a large enough multiplier. A quotient cycle may be spurious.","transitive closure versus bounded-walk relaxation, explicit cycles or independently enumerated longest paths; exact scalar rank checks");
 }
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){const t=a%b;a=b;b=t}return a||1n}
 function Q(a,b=1){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
 const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],fmt=x=>x[1]===1n?String(x[0]):`${x[0]}/${x[1]}`;
 const sum=a=>a.reduce(add,Q(0)),dot=(a,v)=>sum(a.map((x,j)=>mul(Q(x),v[j]))),key=v=>v.map(fmt).join(","),min=(a,b)=>cmp(a,b)<=0n?a:b;
 function* comb(n,k,s=0,a=[]){if(k===0){yield a;return}for(let i=s;i<=n-k;i++)yield* comb(n,k-1,i+1,[...a,i])}
 function solve(A,b){const n=A.length,M=A.map((r,i)=>[...r.map(x=>Q(x)),Q(b[i])]);for(let j=0;j<n;j++){let i=j;while(i<n&&!M[i][j][0])i++;if(i===n)return null;[M[j],M[i]]=[M[i],M[j]];const t=M[j][j];M[j]=M[j].map(v=>div(v,t));for(let k=0;k<n;k++)if(k!==j){const t=M[k][j];M[k]=M[k].map((v,i)=>sub(v,mul(t,M[j][i])))}}return M.map(r=>r[n])}
 function rank(A,d){const M=A.map(r=>r.map(x=>[...x]));let k=0;for(let j=0;j<d&&k<M.length;j++){let i=k;while(i<M.length&&!M[i][j][0])i++;if(i===M.length)continue;[M[k],M[i]]=[M[i],M[k]];const t=M[k][j];M[k]=M[k].map(x=>div(x,t));for(let i=k+1;i<M.length;i++){const u=M[i][j];M[i]=M[i].map((v,j)=>sub(v,mul(u,M[k][j])))}k++}return k}
 const coords=d=>Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>Number(i===j)));
 function lp(E,c,d){
   const H=[...coords(d),...E],b=[...Array(d).fill(0),...E.map(()=>1)],V=new Map();
   for(const ix of comb(H.length,d)){stats.newton.lp_bases++;const w=solve(ix.map(j=>H[j]),ix.map(j=>b[j]));if(w&&H.every((h,j)=>cmp(dot(h,w),Q(b[j]))>=0n))V.set(key(w),w)}
   ok(V.size>0,"LP has no vertices");
   const lam=[...V.values()].map(w=>dot(c,w)).reduce(min),W=[...V.values()].filter(w=>cmp(dot(c,w),lam)===0n);
   ok(lam[0]>0n&&W.every(w=>E.some(e=>cmp(dot(e,w),Q(1))===0n)),"LP optimum normal form");
   return {lam,W,order:rank(W,d),vertices:V.size};
 }
 function chamber(E,i,d){
   const H=[...coords(d),...E.map(e=>e.map((x,j)=>x-E[i][j]))],V=new Map();
   for(const ix of comb(H.length,d-1)){stats.newton.chamber_bases++;const w=solve([Array(d).fill(1),...ix.map(j=>H[j])],[1,...Array(d-1).fill(0)]);if(w&&H.every(h=>dot(h,w)[0]>=0n))V.set(key(w),w)}
   return [...V.values()];
 }
 function newton(id,E,c,expected){
   const d=c.length,L=lp(E,c,d);
   let lam=null;const cells=[];
   for(let i=0;i<E.length;i++){const V=chamber(E,i,d);if(rank(V,d)!==d)continue;stats.newton.nonempty_full_chambers++;
     for(const v of V){const m=dot(E[i],v);if(m[0]>0n){const z=div(dot(c,v),m);lam=lam===null?z:min(lam,z)}}cells.push({i,V})}
   ok(lam!==null&&cmp(lam,L.lam)===0n,"LP/chamber threshold disagreement");
   let order=0;const cert=[];
   for(const {i,V} of cells){const W=V.filter(v=>cmp(dot(c,v),mul(lam,dot(E[i],v)))===0n),k=rank(W,d);order=Math.max(order,k);ok(V.every(v=>cmp(dot(c,v),mul(lam,dot(E[i],v)))>=0n),"ray inequality");cert.push({minimizer:i,vertices:V.map(v=>v.map(fmt)),critical_rank:k})}
   ok(order===L.order&&order>=1&&order<=d,"critical dimension mismatch");
   for(const w of L.W){const v=w.map(x=>div(x,sum(w)));ok(cells.some(({i})=>E.every(e=>cmp(dot(E[i],v),dot(e,v))<=0n)),"optimal ray not covered")}
   if(expected)ok(fmt(lam)===expected[0]&&order===expected[1],"control "+id+" "+fmt(lam)+" "+order);
   stats.newton.fixtures++;stats.newton.by_dimension[d]=(stats.newton.by_dimension[d]||0)+1;stats.newton.critical_orders[order]=(stats.newton.critical_orders[order]||0)+1;
   rec(id,"higher_dimensional_positive_newton",{dimension:d,exponents:E,density_exponents:c.map(x=>x-1),coefficients:"strictly positive fixed coefficients"},{threshold:fmt(lam),divergence_order:order,lp_vertex_count:L.vertices,optimal_face_vertices:L.W.map(v=>v.map(fmt)),full_dimensional_chambers:cert},"In logarithmic coordinates let m(w)=min e·w. Minimize c·w subject to e·w>=1 and w>=0. The critical cone is the cone over the optimal face; its dimension gives real divergence order by triangulating minimizer cones. Compare chamber rays to the LP.","exact active basis enumeration in two formulations sharing rational Gaussian elimination; exact ranks and analytic controls. No explicit triangulation performed.");
 }
 newton("MCR08-C1",[[2,0,0],[0,2,0],[0,0,2]],[1,1,1],["3/2",1]);
 newton("MCR08-C2",[[2,2,2]],[1,1,1],["1/2",3]);
 newton("MCR08-C3",[[2,2,0],[0,0,2]],[1,1,1],["1",2]);
 newton("MCR08-C4",[[2,2,2,2]],[1,1,1,1],["1/2",4]);
 newton("MCR08-C5",[[2,0,2,0],[2,0,0,2],[0,2,2,0],[0,2,0,2]],[1,1,1,1],["1",2]);
 newton("MCR08-C6",[[2,0,0,0],[0,2,0,0],[0,0,2,0],[0,0,0,2]],[1,1,1,1],["2",1]);
 newton("MCR08-C7",[[2,2,2,0],[0,0,0,2]],[1,1,1,1],["1",3]);
 newton("MCR08-C8",[[2,2,2,2]],[1,2,1,2],["1/2",2]);
 for(const d of [3,4]){
   const seen=new Set();
   for(let t=0;t<24;t++){let E,c,k;
     do{E=Array.from({length:3+t%4},()=>Array.from({length:d},()=>rnd(7)));E=E.map(e=>e.some(x=>x)?e:e.map((x,i)=>Number(i===0)));E=[...new Map(E.map(e=>[e.join(","),e])).values()];c=Array.from({length:d},()=>1+rnd(3));k=E.map(e=>e.join(",")).sort().join(";")+"|"+c.join(",")}while(seen.has(k));
     seen.add(k);newton(`MCR08-D${d}-${t+1}`,E,c);
   }
 }
 ok(rows.length===128&&new Set(rows.map(r=>r.id)).size===128,"record count");
 return {rows,stats};
}
const result=generate();
for(const row of result.rows)console.log(JSON.stringify(row));
console.error(JSON.stringify(result.stats,null,2));
