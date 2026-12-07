// Node >=18. CPU-only finite exact replay.
function generate(){
 const rows=[],stats={assertions:0,cases:0,chart_roundtrips:0,exact_fit_rank_checks:0,by_target_rank:{},orders:{},minimal_strata:0,regular_residual:0,nontrivial_residual:0};
 const ok=(v,m)=>{stats.assertions++;if(!v)throw Error(m)};
 const p=101,mod=x=>((x%p)+p)%p;let seed=0x4d435231;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const mat=(r,c,f=()=>0)=>({r,c,v:Array.from({length:r},(_,i)=>Array.from({length:c},(_,j)=>mod(f(i,j))))});
 const zero=(r,c)=>mat(r,c),I=n=>mat(n,n,(i,j)=>Number(i===j)),rand=(r,c)=>mat(r,c,()=>rnd(p));
 const eq=(A,B)=>A.r===B.r&&A.c===B.c&&A.v.every((r,i)=>r.every((v,j)=>v===B.v[i][j]));
 const add=(A,B,s=1)=>{ok(A.r===B.r&&A.c===B.c,"add shape");return mat(A.r,A.c,(i,j)=>A.v[i][j]+s*B.v[i][j])};
 const mul=(A,B)=>{ok(A.c===B.r,"mul shape");return mat(A.r,B.c,(i,j)=>A.v[i].reduce((s,x,k)=>s+x*B.v[k][j],0))};
 const sub=(A,i,r,j,c)=>mat(r,c,(x,y)=>A.v[i+x][j+y]);
 const hc=(A,B)=>{ok(A.r===B.r,"horizontal");return mat(A.r,A.c+B.c,(i,j)=>j<A.c?A.v[i][j]:B.v[i][j-A.c])};
 const vc=(A,B)=>{ok(A.c===B.c,"vertical");return mat(A.r+B.r,A.c,(i,j)=>i<A.r?A.v[i][j]:B.v[i-A.r][j])};
 const block=(A,B,C,D)=>vc(hc(A,B),hc(C,D));
 const inv=x=>{for(let j=1;j<p;j++)if(mod(x*j)===1)return j;throw Error("noninvertible")};
 function elim(A,n){const M=A.map(r=>r.slice());let k=0;for(let j=0;j<n&&k<M.length;j++){let i=k;while(i<M.length&&!M[i][j])i++;if(i===M.length)continue;[M[i],M[k]]=[M[k],M[i]];const t=inv(M[k][j]);M[k]=M[k].map(x=>mod(x*t));for(let i=0;i<M.length;i++)if(i!==k&&M[i][j]){const t=M[i][j];M[i]=M[i].map((x,l)=>mod(x-t*M[k][l]))}k++}return {M,k}}
 const rank=A=>elim(A.v,A.c).k;
 function gl(n){return mul(mat(n,n,(i,j)=>i===j?1:i>j?rnd(p):0),mat(n,n,(i,j)=>i===j?1+rnd(p-1):i<j?rnd(p):0))}
 function inverse(A){ok(A.r===A.c,"square");const n=A.r,{M,k}=elim(hc(A,I(n)).v,n);ok(k===n,"inverse rank");const B=mat(n,n,(i,j)=>M[i][n+j]);ok(eq(mul(A,B),I(n))&&eq(mul(B,A),I(n)),"inverse certificate");return B}
 const fmt=n=>n%2?`${n}/2`:String(n/2);
 function origin(m,r,n){if(!m||!r||!n)return {twice:0,order:0};const costs=Array.from({length:Math.min(m,r)+1},(_,j)=>(m-j)*(r-j)+n*j),twice=Math.min(...costs),order=costs.filter(v=>v===twice).length;
 const w=Array.from({length:Math.min(m,r)},(_,i)=>Math.abs(m-r)+2*i+1);ok(w.reduce((a,b)=>a+Math.min(n,b),0)===twice&&1+w.filter(b=>b===n).length===order,"spectral replay");return {twice,order}}
 function local(m,n,r,s,a,b){const L=a*n+(m-a)*b,shape=[m-a,r-a-b+s,n-b],t=origin(...shape);return {regular_squares:L,residual_shape:shape,twice_threshold:L+t.twice,threshold:fmt(L+t.twice),divergence_order:t.order||1}}
 function canonical(m,n,r,s,a,b){
   const h=r-a,ell=b-s;
   const A=mat(m,r,(i,j)=>Number(i===j&&i<a));
   const B=mat(r,n,(i,j)=>Number(i===j&&i<s||i>=a&&i<a+ell&&j===s+i-a));
   const M=mat(m,n,(i,j)=>Number(i===j&&i<s));
   ok(rank(A)===a&&rank(B)===b&&rank(M)===s&&eq(mul(A,B),M),"canonical exact fit");
   const G=gl(r),P=gl(m),Q=gl(n);
   const Ag=mul(mul(P,A),inverse(G)),Bg=mul(mul(G,B),Q),Mg=mul(mul(P,M),Q);
   ok(rank(Ag)===a&&rank(Bg)===b&&rank(Mg)===s&&eq(mul(Ag,Bg),Mg),"basis transformed fit");
   stats.exact_fit_rank_checks++;
   return {base_A:Ag.v,base_B:Bg.v,target_M:Mg.v};
 }
 function chart(m,n,r,s,a,b){
   const h=r-a,ell=b-s,k=h-ell,mp=m-a,np=n-b,n0=n-s;
   const P=gl(a),Pi=inverse(P),Q=rand(a,h),C=rand(a,n);
   const C0=mat(a,n,(i,j)=>Number(i===j&&i<s));
   const Vleft=rand(h,s),V11=gl(ell),Vi=inverse(V11),V12=rand(ell,np),V21=rand(k,ell),W=rand(k,np),D2=rand(mp,k),E=rand(mp,ell);
   const Vright=block(V11,V12,V21,add(W,mul(mul(V21,Vi),V12)));
   const D1=mul(add(E,mul(D2,V21),-1),Vi),D=hc(D1,D2),V=hc(Vleft,Vright);
   const F=rand(mp,s),Trest=rand(mp,a-s),T=hc(add(F,mul(D,Vleft),-1),Trest);
   const A=block(P,Q,mul(T,P),add(D,mul(T,Q))),B=vc(mul(Pi,add(C,mul(Q,V),-1)),V);
   // Read back from raw A,B (no reuse of hidden coordinates).
   const PP=sub(A,0,a,0,a),QQ=sub(A,0,a,a,h),RR=sub(A,a,mp,0,a),SS=sub(A,a,mp,a,h),TT=mul(RR,inverse(PP));
   const UU=sub(B,0,a,0,n),VV=sub(B,a,h,0,n),CC=add(mul(PP,UU),mul(QQ,VV)),DD=add(SS,mul(TT,QQ),-1);
   const FF=add(sub(TT,0,mp,0,s),mul(DD,sub(VV,0,h,0,s)));
   const v11=sub(VV,0,ell,s,ell),v12=sub(VV,0,ell,b,np),v21=sub(VV,ell,k,s,ell),v22=sub(VV,ell,k,b,np),vi=inverse(v11);
   const d1=sub(DD,0,mp,0,ell),d2=sub(DD,0,mp,ell,k);
   const EE=add(mul(d1,v11),mul(d2,v21)),WW=add(v22,mul(mul(v21,vi),v12),-1);
   ok(eq(CC,C)&&eq(DD,D)&&eq(TT,T)&&eq(FF,F)&&eq(EE,E)&&eq(WW,W)&&eq(d2,D2),"chart roundtrip");
   const top=add(C,C0,-1),res=mul(D2,W),low=hc(hc(F,E),add(mul(mul(E,Vi),V12),res));
   const M=vc(C0,zero(mp,n));
   ok(eq(add(mul(A,B),M,-1),vc(top,add(mul(T,top),low))),"exact residual decomposition");
   ok(eq(add(mul(D,Vright),hc(E,add(mul(mul(E,Vi),V12),res)),-1),zero(mp,n0)),"second Schur replay");
   stats.chart_roundtrips++;
   return {A:A.v,B:B.v,M:M.v,C_minus_C0:top.v,F:F.v,E:E.v,D2:D2.v,W:W.v,residual_product:res.v};
 }
 for(let m=1;m<=4;m++)for(let n=1;n<=4;n++)for(let r=1;r<=4;r++)for(let s=1;s<=Math.min(m,n,r);s++)for(let a=s;a<=Math.min(m,r);a++)for(let b=s;b<=Math.min(n,r+s-a);b++){
   const t=local(m,n,r,s,a,b),base=local(m,n,r,s,s,s),old=local(m-s,n-s,r-s,0,a-s,b-s);
   // If the reduced loss has no variables, its contribution is exactly zero.
   ok(t.twice_threshold===s*(m+n-s)+old.twice_threshold,"rank-s reduction");ok(t.divergence_order===old.divergence_order,"order rank-s reduction");
   ok(t.twice_threshold>=base.twice_threshold,"minimal stratum lower bound");
   if(t.twice_threshold===base.twice_threshold)ok(t.divergence_order<=base.divergence_order,"minimal stratum order");
   if(a===s&&b===s)stats.minimal_strata++;
   const c=canonical(m,n,r,s,a,b),sample=chart(m,n,r,s,a,b);
   stats.cases++;stats.by_target_rank[s]=(stats.by_target_rank[s]||0)+1;stats.orders[t.divergence_order]=(stats.orders[t.divergence_order]||0)+1;
   if(t.residual_shape.every(x=>x>0))stats.nontrivial_residual++;else stats.regular_residual++;
   rows.push({id:`MCR13-${m}-${n}-${r}-${s}-${a}-${b}`,family:"nonzero_exact_fit_stratum",input:{m,n,r,s,a,b,field:p,...c,pivot_chart_sample:{A:sample.A,B:sample.B,M:sample.M}},target:{...t,minimal_rank_stratum:base,chart:{C_minus_C0:sample.C_minus_C0,F:sample.F,E:sample.E,D2:sample.D2,W:sample.W,residual_product:sample.residual_product}},proof_hint:"Adapt the bases to A and the rank-s target. Split off the first a output rows, then the first s target columns and a rank-(b-s) pivot in the remaining latent factor. Bounded block shears leave regular squares and a smaller zero-product loss.",evidence:"exact finite-field rank and chart inversion, product decomposition and integer threshold comparisons; real analytic proof separate",provenance:"MathCan original MCR-13 nonzero exact-fit extension; classical reduced-rank geometry",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false});
 }
 ok(rows.length===stats.cases&&new Set(rows.map(x=>x.id)).size===rows.length,"record count");
 return {rows,stats};
}
const result=generate();
for(const row of result.rows)console.log(JSON.stringify(row));
console.error(JSON.stringify(result.stats,null,2));
