// Node >=18. CPU-only finite replay. JSONL stdout, receipt stderr.
function generate(){
 const rows=[],stats={assertions:0,split_spectrum:0,invertible_split:0,singular_split:0,real_thresholds:0,unresolved_zero_blocks:0,rank_one:0,latent_identity:0,real_compatible_latent:0,latent_jacobians:0,finite_reconstruction:0,orders:{},resonant_split:0,by_latent_k:{}};
 const ok=(v,m)=>{stats.assertions++;if(!v)throw Error(m)};
 let seed=0x4d435214;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 function frac(a,b=1){const g=gcd(a,b);return [a/g,b/g]}
 const fmt=q=>q[1]===1?String(q[0]):q.join("/");
 const plus=(a,b)=>frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
 function model(p){
   const mod=x=>((x%p)+p)%p;
   const mat=(r,c,f=()=>0)=>({r,c,v:Array.from({length:r},(_,i)=>Array.from({length:c},(_,j)=>mod(f(i,j))))});
   const Z=(r,c)=>mat(r,c),I=n=>mat(n,n,(i,j)=>Number(i===j)),unit=(r,c,a,b)=>mat(r,c,(i,j)=>Number(i===a&&j===b)),rand=(r,c)=>mat(r,c,()=>rnd(p));
   const eq=(A,B)=>A.r===B.r&&A.c===B.c&&A.v.every((r,i)=>r.every((x,j)=>x===B.v[i][j]));
   const add=(A,B,s=1)=>{ok(A.r===B.r&&A.c===B.c,"add shape");return mat(A.r,A.c,(i,j)=>A.v[i][j]+s*B.v[i][j])};
   const scale=(A,t)=>mat(A.r,A.c,(i,j)=>A.v[i][j]*t);
   const mul=(A,B)=>{ok(A.c===B.r,"mul shape");return mat(A.r,B.c,(i,j)=>A.v[i].reduce((s,x,k)=>mod(s+x*B.v[k][j]),0))};
   const pow=(A,k)=>{let z=I(A.r);for(let i=0;i<k;i++)z=mul(z,A);return z};
   const spow=(a,k)=>{let z=1;for(let i=0;i<k;i++)z=mod(z*a);return z};
   const inv=x=>{x=mod(x);ok(x!==0,"inverse zero");return spow(x,p-2)};
   const flat=A=>A.v.flat(),diag=a=>mat(a.length,a.length,(i,j)=>i===j?a[i]:0);
   function elimination(A,n){const M=A.map(r=>r.slice());let k=0;for(let j=0;j<n&&k<M.length;j++){let i=k;while(i<M.length&&!M[i][j])i++;if(i===M.length)continue;[M[i],M[k]]=[M[k],M[i]];const t=inv(M[k][j]);M[k]=M[k].map(x=>mod(x*t));for(let i=0;i<M.length;i++)if(i!==k&&M[i][j]){const t=M[i][j];M[i]=M[i].map((v,j)=>mod(v-t*M[k][j]))}k++}return {M,k}}
   const rank=A=>elimination(A.v,A.c).k;
   function gl(n){return mul(mat(n,n,(i,j)=>i===j?1:i>j?rnd(p):0),mat(n,n,(i,j)=>i===j?1+rnd(p-1):i<j?rnd(p):0))}
   function inverse(A){const {M,k}=elimination(A.v.map((r,i)=>[...r,...I(A.r).v[i]]),A.r);ok(k===A.r,"inverse rank");const B=mat(A.r,A.c,(i,j)=>M[i][A.c+j]);ok(eq(mul(A,B),I(A.r))&&eq(mul(B,A),I(A.r)),"inverse check");return B}
   function dp(A,k,H){const P=Array.from({length:k},(_,i)=>pow(A,i));let R=Z(A.r,A.c);for(let i=0;i<k;i++)R=add(R,mul(mul(P[i],H),P[k-1-i]));return R}
   function linrank(m,n,outdim,f){const cs=[];for(let i=0;i<m;i++)for(let j=0;j<n;j++)cs.push(flat(f(unit(m,n,i,j))));return rank(mat(outdim,cs.length,(i,j)=>cs[j][i]))}
   function binom(n,k){let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return a}
   function g(A,k){let R=Z(A.r,A.c);for(let j=0;j<k;j++)R=add(R,scale(pow(A,j),binom(k,j+1)));return R}
   function dg(A,k,H){let R=Z(A.r,A.c);for(let j=1;j<k;j++)R=add(R,scale(dp(A,j,H),binom(k,j+1)));return R}
   return {p,mod,mat,Z,I,unit,rand,eq,add,scale,mul,pow,spow,inv,flat,diag,rank,gl,inverse,dp,linrank,g,dg};
 }
 const rec=(id,family,input,target,proof_hint,evidence)=>rows.push({id,family,input,target,proof_hint,evidence,provenance:"MathCan MCR-14 independent synthetic residual recurrence and reconstruction exercises",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false});
 // 120 split real spectra: cover exact ties, resonances, zero blocks, repeated eigenvalues and regular cases.
 const R=model(65521);
 for(let d=2;d<=6;d++)for(let k=2;k<=7;k++)for(let v=0;v<4;v++){
   let eigen;
   if(v===0)eigen=Array.from({length:d},(_,i)=>i%2?-1:1);
   else if(v===1)eigen=Array.from({length:d},(_,i)=>i===0?0:i%2?-2:2);
   else if(v===2)eigen=Array.from({length:d},(_,i)=>i<Math.min(d,2+(k%2))?0:1);
   else eigen=Array.from({length:d},(_,i)=>[-3,-2,-1,1,2,3][(i+k)%6]);
   const D=R.diag(eigen),S=R.gl(d),Si=R.inverse(S),B=R.mul(R.mul(S,D),Si),A=R.add(B,R.I(d),-1),H=R.rand(d,d);
   const c=eigen.map((x,i)=>eigen.map((y,j)=>{let z=0;for(let a=0;a<k;a++)z=R.mod(z+R.spow(x,a)*R.spow(y,k-1-a));const realZero=x===y?x===0:x**k===y**k;ok((z===0)===realZero,"accidental field resonance");return z}));
   const expected=c.flat().filter(x=>x!==0).length,z=eigen.filter(x=>x===0).length,byEigen={};
   for(const x of eigen)if(x!==0)byEigen[x]=(byEigen[x]||0)+1;
   const cross=eigen.reduce((s,x)=>s+eigen.filter(y=>x**k!==y**k).length,0),regular=cross+Object.values(byEigen).reduce((s,m)=>s+m*m,0);
   ok(expected===regular,"rank counting identity");
   const actual=R.linrank(d,d,d*d,E=>R.dp(B,k,E));ok(actual===expected,"split derivative rank");
   const HH=R.mul(R.mul(Si,H),S),entry=R.mat(d,d,(i,j)=>c[i][j]*HH.v[i][j]);ok(R.eq(R.dp(B,k,H),R.mul(R.mul(S,entry),Si)),"divided difference entry identity");
   const resonant=eigen.reduce((s,x)=>s+eigen.filter(y=>x!==y&&x**k===y**k).length,0);
   ok(d*d-regular===z*z+resonant,"kernel decomposition");
   // Conjugate a representative resonant pair through the centralizer of the target.
   let tested=false;
   for(let i=0;i<d&&!tested;i++)for(let j=0;j<d&&!tested;j++)if(eigen[i]!==eigen[j]&&eigen[i]**k===eigen[j]**k){
      const X=R.unit(d,d,i,j),G=R.add(R.I(d),X),Gi=R.add(R.I(d),X,-1),C=R.mul(R.mul(G,D),Gi);
      ok(!R.eq(C,D)&&R.eq(R.pow(C,k),R.pow(D,k)),"resonant orbit preserves target");tested=true;
   }
   if(resonant){ok(tested,"missing resonance control");stats.resonant_split++}
   let local=null;
   if(z===0)local={threshold:fmt(frac(regular,2)),divergence_order:1};
   else if(z===1)local={threshold:fmt(plus(frac(regular,2),frac(1,2*k))),divergence_order:1};
   else if(z===2){const a=frac(3,2*(k-1)),b=frac(2,k),ang=a[0]*b[1]-b[0]*a[1],t=ang<=0?a:b;
     local={threshold:fmt(plus(frac(regular,2),t)),divergence_order:ang===0?3:ang>0?2:1};}
   stats.split_spectrum++;stats[z?"singular_split":"invertible_split"]++;
   if(local){stats.real_thresholds++;stats.orders[local.divergence_order]=(stats.orders[local.divergence_order]||0)+1}else stats.unresolved_zero_blocks++;
   rec(`MCR14-S-${d}-${k}-${v}`,"semisimple_residual_power",{d,k,real_eigenvalues:eigen,field:R.p,residual_A:A.v,shifted_B:B.v,perturbation:H.v},{target:R.pow(B,k).v,jacobian_rank:regular,zero_eigenspace_dimension:z,resonant_mixing_dimension:resonant,real_local_formula:local},"Split into target-power spectral groups. Divided differences give the derivative. A local conjugacy chart separates distinct target groups, with free resonant directions inside nonzero groups and the zero-block power as residual.","exact modular Jacobian ranks, entrywise derivative replay and target-preserving resonant conjugation; real local proof separate");
 }
 // Full-rank latent identity returns. Every spectrum uses roots of unity other than 1,
 // paired under complex conjugation to define a valid real semisimple spectral type.
 const F=model(97),g0=Array.from({length:95},(_,i)=>i+2).find(a=>new Set(Array.from({length:96},(_,j)=>F.spow(a,j))).size===96);
 ok(!!g0,"primitive root");
 for(const k of [2,3,4,6,8,12]){
   for(let mode=0;mode<6;mode++){
     const js=[];
     if(k%2===0&&mode%3!==1){for(let j=0;j<1+mode%3;j++)js.push(k/2)}
     if(k>2){const count=1+mode%2;for(let j=0;j<count;j++){const a=1+((j+Math.floor(mode/2))%Math.floor((k-1)/2));js.push(a,k-a)}}
     if(!js.length)js.push(k/2);
     js.sort((a,b)=>a-b);
     const r=js.length,d=r+1,roots=js.map(j=>F.spow(g0,(96/k)*j)),C=F.diag(roots.map(x=>F.mod(x-1)));
     ok(roots.every(x=>x!==1&&F.spow(x,k)===1),"unity roots");
     const S=F.gl(d),Si=F.inverse(S),U=F.mul(S,F.mat(d,r,(i,j)=>Number(i===j))),V=F.mul(F.mat(r,d,(i,j)=>j<r?C.v[i][j]:rnd(F.p)),Si);
     ok(F.rank(U)===r&&F.rank(V)===r&&F.eq(F.mul(V,U),C),"full latent ranks");
     const A=F.mul(U,V),B=F.add(F.I(d),A);ok(F.eq(F.pow(B,k),F.I(d))&&F.eq(F.g(C,k),F.Z(r,r)),"identity target");
     const mult={};for(const j of js)mult[j]=(mult[j]||0)+1;
     const expected=Object.values(mult).reduce((s,m)=>s+m*m,0);
     ok(js.every(j=>mult[j]===mult[k-j]),"nonreal spectrum cannot be paired");
     const jr=F.linrank(r,r,r*r,H=>F.dg(C,k,H));ok(jr===expected,"latent polynomial rank");
     const surj=F.linrank(r,d,r*r,H=>F.mul(H,U));ok(surj===r*r,"latent submersion");
     const actualV=F.linrank(r,d,d*d,H=>F.dp(B,k,F.mul(U,H)));
     ok(actualV===expected,"full residual derivative rank through V");
     const H=F.rand(r,d),pred=F.mul(F.mul(U,F.dg(C,k,F.mul(H,U))),V);
     ok(F.eq(F.dp(B,k,F.mul(U,H)),pred),"latent derivative transfer");
     const V2=F.add(V,H),C2=F.mul(V2,U),B2=F.add(F.I(d),F.mul(U,V2));
     ok(F.eq(F.add(F.pow(B2,k),F.I(d),-1),F.mul(F.mul(U,F.g(C2,k)),V2)),"residual polynomial factorization");
     stats.latent_identity++;stats.real_compatible_latent++;stats.latent_jacobians++;stats.by_latent_k[k]=(stats.by_latent_k[k]||0)+1;
     rec(`MCR14-L-${k}-${mode}`,"latent_residual_identity",{d,r,k,root_indices:js,field:F.p,primitive_root:g0,U:U.v,V:V.v,real_spectral_type:"conjugation invariant multiplicities of nontrivial complex k-th roots"},{latent_matrix:C.v,identity_target:true,latent_polynomial_jacobian_rank:jr,full_V_derivative_rank:actualV,real_local_threshold:fmt(frac(expected,2)),divergence_order:1},"Expand (I+UV)^k-I=U*g_k(VU)*V. Full rank factors give norm comparability and a submersion. g_k has simple roots; equal-root blocks give nonzero derivatives while distinct roots have vanishing divided differences. Conjugation orbit of root blocks is the smooth exact-fit set.","exact finite-field root, factorization, submersion and derivative-rank replay; real conjugate-compatible spectral type analyzed separately");
   }
 }
 // Real rank-one residual models, including zero vectors and resonant nonzero overlap.
 for(let d=2;d<=6;d++)for(let k=2;k<=7;k++)for(let mode=0;mode<3;mode++){
   const G=R.gl(d),Gi=R.inverse(G),u=mode===0?R.Z(d,1):R.mul(G,R.unit(d,1,0,0));
   const v=mode===0?R.Z(1,d):mode===1?R.Z(1,d):R.mul(R.scale(R.unit(1,d,0,0),-2),Gi);
   const A=R.mul(u,v),alpha=R.mul(v,u),B=R.add(R.I(d),A),val=R.g(alpha,k).v[0][0];
   ok(R.eq(R.add(R.pow(B,k),R.I(d),-1),R.scale(A,val)),"rank-one residual identity");
   const exact=R.eq(R.pow(B,k),R.I(d));ok(exact===(mode!==2||k%2===0),"rank-one return condition");
   const local=mode===0?{threshold:fmt(frac(d,2)),divergence_order:2}:mode===1?{threshold:fmt(frac(d,2)),divergence_order:1}:k%2===0?{threshold:"1/2",divergence_order:1}:{threshold:"infinity",divergence_order:0};
   stats.rank_one++;
   rec(`MCR14-R-${d}-${k}-${mode}`,"rank_one_residual_return",{d,k,base_case:["both_zero","one_zero","nonzero_overlap_minus_two"][mode],field:R.p,u:u.v,v:v.v},{overlap:alpha.v[0][0],polynomial_value:val,identity_target:exact,real_local_formula:local},"Near zero overlap g_k(0)=k is a positive-norm unit, so the old outer-product loss returns. At overlap -2 for even k the nonzero-factor return has a simple transverse root; odd k has no zero there.","exact modular rank-one polynomial identity and return test; real local integration separate");
 }
 // Independently selected integer spectral reconstruction tasks. Targets use signed
 // integer powers, not modular arithmetic or previously sampled matrices.
 for(let i=0;i<24;i++){
   const d=3+i%4,k=2+Math.floor(i/4),e=Array.from({length:d},(_,j)=>[-2,-1,0,1,2][(i*3+j*j+j)%5]);
   const powers=e.map(x=>x**k),rank=e.reduce((s,x,a)=>s+e.filter((y,b)=>x===y?x!==0:powers[a]!==powers[b]).length,0);
   const z=e.filter(x=>x===0).length,res=e.reduce((s,x,a)=>s+e.filter((y,b)=>x!==y&&powers[a]===powers[b]).length,0);
   ok(rank+z*z+res===d*d,"fresh reconstruction count");
   stats.finite_reconstruction++;
   rec(`MCR14-T-${i+1}`,"finite_spectral_reconstruction",{eigenvalues:e,k,question:"derive rank and kernel counts using integer powers"},{dimension:d,powers,jacobian_rank:rank,zero_block_dimension:z,resonant_pairs:res,lean_closed_certificate_name:`MathCan.ResolutionTransfer.ResidualPower.Finite.case${String(i+1).padStart(2,"0")}`},"Apply the equal-eigenvalue and distinct-eigenvalue divided-difference criteria, then account for the zero block and resonant pairs.","integer enumeration; separate candidate closed Lean decision certificates");
 }
 ok(rows.length===270&&new Set(rows.map(x=>x.id)).size===270,"record count "+rows.length);
 return {rows,stats};
}
const result=generate();
for(const row of result.rows)console.log(JSON.stringify(row));
console.error(JSON.stringify(result.stats,null,2));
