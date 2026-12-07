// Node >=18, no dependencies. JSONL stdout, receipt stderr.
function generate(){
 const rows=[],stats={assertions:0,newton:{cases:0,cones:0,grid:0,simple:0,double:0},hasse:{cases:0,product_coefficients:0,composition_coefficients:0,invariant:0,noninvariant:0},boundary:{cases:0,charts:0,overlaps:0,rejected_mutations:0}};
 const ok=(v,msg)=>{stats.assertions++;if(!v)throw Error(msg)};
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){const t=a%b;a=b;b=t}return a||1n}
 function q(a,b=1){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero divisor");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
 const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],fmt=x=>x[1]===1n?String(x[0]):`${x[0]}/${x[1]}`;
 const sum=x=>x.reduce(add,q(0)),dot=(e,w)=>sum(e.map((v,j)=>mul(q(v),w[j]))),min=(a,b)=>cmp(a,b)<=0n?a:b;
 const line=(e,s)=>add(mul(q(e[0]),s),mul(q(e[1]),sub(q(1),s))),eq=(a,b)=>cmp(a,b)===0n;
 function rec(id,family,input,target,proof_hint,evidence){rows.push({id,family,input,target,proof_hint,evidence,provenance:"MathCan original synthetic MCR-03B/04/05/06; Resolution-inspired",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false})}
 function newton(id,E,c){
   const pts=[q(0),q(1)];
   for(let i=0;i<E.length;i++)for(let j=i+1;j<E.length;j++){
     const [a,b]=E[i],[u,v]=E[j],den=a-b-u+v;
     if(den){const s=q(v-b,den);if(cmp(s,q(0))>0n&&cmp(s,q(1))<0n&&!pts.some(t=>eq(t,s)))pts.push(s)}
   }
   pts.sort((a,b)=>Number(cmp(a,b)));
   const vals=pts.map(s=>E.map(e=>line(e,s)).reduce(min)),cs=pts.map(s=>line(c,s));
   let lam=null;for(let i=0;i<pts.length;i++)if(vals[i][0]>0n){const z=div(cs[i],vals[i]);lam=lam===null?z:min(lam,z)}
   ok(lam!==null&&lam[0]>0n,"finite positive threshold");
   const critical=pts.map((s,i)=>eq(cs[i],mul(lam,vals[i]))),cones=[];
   let order=0,total=q(0);const testS=div(lam,q(2));
   for(let i=0;i+1<pts.length;i++){
     const lo=pts[i],hi=pts[i+1],mid=div(add(lo,hi),q(2)),v=E.map(e=>line(e,mid)),mn=v.reduce(min),winner=v.findIndex(t=>eq(t,mn));
     for(const j of [i,i+1]){ok(eq(line(E[winner],pts[j]),vals[j]),"endpoint minimizer");ok(cmp(cs[j],mul(lam,vals[j]))>=0n,"threshold certificate")}
     const A=sub(cs[i],mul(testS,vals[i])),B=sub(cs[i+1],mul(testS,vals[i+1])),det=sub(hi,lo);
     ok(A[0]>0n&&B[0]>0n&&det[0]>0n,"integrable sector");
     const contribution=div(det,mul(A,B));total=add(total,contribution);
     const k=Number(critical[i])+Number(critical[i+1]);order=Math.max(order,k);
     cones.push({lo:fmt(lo),hi:fmt(hi),winner,critical_rays:k,dominant_integral_at_half_threshold:fmt(contribution)});
   }
   for(let j=0;j<=128;j++){
     const s=q(j,128),v=E.map(e=>line(e,s)).reduce(min);
     ok(cmp(line(c,s),mul(lam,v))>=0n,"grid lower bound");
     const cell=cones.findIndex((_,i)=>cmp(pts[i],s)<=0n&&cmp(s,pts[i+1])<=0n);
     ok(cell>=0&&eq(line(E[cones[cell].winner],s),v),"grid chamber value");stats.newton.grid++;
   }
   ok(order>=1&&order<=2,"positive divergence order");
   stats.newton.cases++;stats.newton.cones+=cones.length;stats.newton[order===1?"simple":"double"]++;
   rec(id,"positive_newton_integral",{exponents:E,density_exponents:c.map(x=>x-1),coefficients:"arbitrary strictly positive fixed coefficients",domain:"(0,1)^2"},{threshold:fmt(lam),divergence_order:order,rays:pts.map((s,i)=>({s:fmt(s),m:fmt(vals[i]),critical:critical[i]})),cones,dominant_integral_at_half_threshold:fmt(total)},"Use logarithmic coordinates. On each cone a single exponent attains the minimum; integration factors along the bounding rays. Positive coefficients give uniform comparison with the dominant monomial.","exact rational crossings, endpoint inequalities, cone-integral arithmetic and grid replay; written analytic proof separate");
   return [fmt(lam),order,fmt(total)];
 }
 const examples=[
   [[[4,0],[2,2],[0,6]],[1,1],["1/2",2]],[[[4,0],[0,6]],[1,1],["5/12",1]],[[[2,0],[0,2]],[1,1],["1",1]],[[[2,2]],[1,1],["1/2",2]],[[[3,1]],[1,1],["1/3",1]],[[[4,0],[1,1],[0,4]],[1,1],["1",2]],[[[4,0],[2,2],[0,4]],[1,1],["1/2",1]],[[[4,0],[2,2],[0,6]],[2,1],["3/4",1]]
 ];
 for(let i=0;i<examples.length;i++){const [E,c,want]=examples[i],got=newton(`MCR03B-C${i+1}`,E,c);ok(got[0]===want[0]&&got[1]===want[1],"analytic control "+i+" got "+got)}
 for(let a=2;a<=9;a++)for(let b=2;b<=9;b++)newton(`MCR03B-G${a}-${b}`,[[2*a,0],[0,2*b],[1+(a+b)%a,1+(2*a+b)%b],[a,b]],[1+(a%3===0?1:0),1+(b%4===0?1:0)]);
 function mod(x,p){return ((x%p)+p)%p}
 function pascal(n,p){const a=[[1]];for(let i=1;i<=n;i++)a.push(Array.from({length:i+1},(_,j)=>mod((a[i-1][j-1]||0)+(a[i-1][j]||0),p)));return a}
 const trim=a=>{while(a.length>0&&a[a.length-1]===0)a.pop();return a};
 function polyAdd(a,b,p){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]||0)+(b[i]||0),p)))}
 function scale(a,k,p){return trim(a.map(x=>mod(x*k,p)))}
 function polyMul(a,b,p){if(!a.length||!b.length)return [];const r=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=mod(r[i+j]+a[i]*b[j],p);return trim(r)}
 const same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 function H(a,k,p,P){if(k>=a.length)return [];return trim(a.slice(k).map((x,i)=>mod(x*P[i+k][k],p)))}
 for(const p of [2,3,5,7])for(let i=0;i<16;i++){
   const T=2+i%8;let pp=1;while(pp<T)pp*=p;
   const f=Array(2*pp+4).fill(0),g=trim([1%p,(i+1)%p,1,1]);
   f[0]=i%p;f[pp]=1;f[2*pp]=1;
   if(i%2){let n=1+(i*3)%(2*pp);if(n%pp===0)n++;f[n]=1;}
   trim(f);
   const P=pascal(f.length+g.length+T,p),Ds=Array.from({length:T},(_,k)=>H(f,k,p,P));
   const invariant=Ds.slice(1).every(x=>!x.length),supportCondition=f.every((a,n)=>a===0||n%pp===0);
   ok(invariant===supportCondition&&invariant===(i%2===0),"truncated translation invariant criterion");
   for(let k=0;k<T;k++){
     const left=H(polyMul(f,g,p),k,p,P);let right=[];
     for(let j=0;j<=k;j++)right=polyAdd(right,polyMul(H(f,j,p,P),H(g,k-j,p,P),p),p);
     ok(same(left,right),"Hasse product");stats.hasse.product_coefficients++;
     for(let j=0;j<T-k;j++){
       ok(same(H(H(f,k,p,P),j,p,P),scale(H(f,k+j,p,P),P[k+j][j],p)),"Hasse composition");stats.hasse.composition_coefficients++;
     }
   }
   let power=Array.from({length:T},(_,k)=>k===0?[1]:[]),expansion=Array.from({length:T},()=>[]);
   for(let n=0;n<f.length;n++){
     for(let k=0;k<T;k++)expansion[k]=polyAdd(expansion[k],scale(power[k],f[n],p),p);
     power=power.map((a,k)=>polyAdd(a.length?[0,...a]:[],k?power[k-1]:[],p));
   }
   ok(expansion.every((a,k)=>same(a,Ds[k])),"independent truncated translation");
   stats.hasse.cases++;stats.hasse[invariant?"invariant":"noninvariant"]++;
   rec(`MCR04-P${p}-${i+1}`,"truncated_hasse_translation",{p,T,f,g,coefficient_order:"ascending",modulus:"t^T"},{Hasse_coefficients:Ds,invariant,required_exponent_divisor:pp,first_nonzero_positive_order:Ds.findIndex((a,k)=>k>0&&a.length>0)},"Compare coefficients of translated products and of f(x+s+t). Frobenius gives the first nonzero positive Hasse order p^v_p(n) for a monomial. Distinct input exponents cannot cancel at a fixed order.","modular Pascal coefficients, repeated bivariate multiplication, all truncated product and composition identities");
 }
 function reconstruct(r){const total=sum(r);if(total[0]<=0n||r.some(a=>a[0]<0n))throw Error("invalid chart");return r.map(x=>div(x,total))}
 function chartsFor(w){return w.flatMap((x,i)=>x[0]===0n?[]:[{i,r:w.map(y=>div(y,x))}])}
 function validate(charts,d){
   if(!charts.length)return false;
   for(const {i,r} of charts)if(i<0||i>=d||r.length!==d||!eq(r[i],q(1))||r.some(x=>x[0]<0n))return false;
   const w=reconstruct(charts[0].r);
   if(new Set(charts.map(c=>c.i)).size!==charts.length||charts.length!==w.filter(x=>x[0]>0n).length)return false;
   return charts.every(({i,r})=>w[i][0]>0n&&reconstruct(r).every((v,j)=>eq(v,w[j])));
 }
 for(let d=2;d<=5;d++)for(let i=0;i<12;i++){
   const n=Array.from({length:d},(_,j)=>j===0?i:j===1?11-i:(i*(j+1)+j)%7);
   if(i===0||i===11)for(let j=2;j<d;j++)n[j]=0;
   const w=reconstruct(n.map(x=>q(x))),C=chartsFor(w);
   ok(validate(C,d),"valid chart family");
   for(const a of C){
     ok(reconstruct(a.r).every((x,j)=>eq(x,w[j])),"recovery");stats.boundary.charts++;
     for(const b of C){ok(a.r[b.i][0]>0n,"chart overlap positivity");ok(a.r.every((v,j)=>eq(div(v,a.r[b.i]),b.r[j])),"transition cocycle");stats.boundary.overlaps++}
   }
   let bad,mutation;
   if(C.length>=2){const [a,b]=C;bad=C.map((c,k)=>k!==1?c:{i:b.i,r:b.r.map((x,j)=>j===a.i?add(x,q(1)):x)});mutation="add one to a nonanchor ratio in the second chart"}
   else{bad=[{i:C[0].i,r:C[0].r.map((x,j)=>j===C[0].i?q(2):x)}];mutation="change normalized anchor from one to two"}
   ok(!validate(bad,d),"incompatible chart accepted");stats.boundary.rejected_mutations++;stats.boundary.cases++;
   const E=Array.from({length:d+1},(_,j)=>Array.from({length:d},(_,k)=>(j+2*k+i)%5));
   rec(`MCR05-D${d}-${i+1}`,"valuation_projective_gluing",{dimension:d,charts:C.map(({i,r})=>({anchor:i,ratios:r.map(fmt)})),exponents:E,index_base:0,malformed_charts:bad.map(({i,r})=>({anchor:i,ratios:r.map(fmt)})),mutation},{weights:w.map(fmt),support:w.flatMap((x,j)=>x[0]>0n?[j]:[]),monomial_values:E.map(e=>fmt(dot(e,w))),ideal_value:fmt(E.map(e=>dot(e,w)).reduce(min)),malformed_accepted:false},"Normalize ratios by their sum; all reconstructions must agree. On overlap divide by the new anchor. A complete chart family must have precisely the positive anchors.","exact rational reconstruction, all pairwise transitions, adversarial chart corruption");
 }
 ok(rows.length===184&&new Set(rows.map(r=>r.id)).size===184,"record count");
 return {rows,stats};
}
const result=generate();
for(const row of result.rows)console.log(JSON.stringify(row));
console.error(JSON.stringify(result.stats,null,2));
