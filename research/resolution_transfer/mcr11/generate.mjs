// Node >=18; no dependencies. JSONL stdout; finite receipt stderr.
function generate(){
  const rows=[],stats={assertions:0,zero_strata:0,chart_roundtrips:0,derivative_checks:0,gauge_checks:0,rank_one_targets:0,local_formula_cases:0,residual_rank_unknown:0,orders:{},by_residual:{}};
  const ok=(b,m)=>{stats.assertions++;if(!b)throw Error(m)};
  let seed=0x4d435231;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
  const p=101,mod=x=>((x%p)+p)%p;
  function inv(x){x=mod(x);for(let i=1;i<p;i++)if(mod(x*i)===1)return i;throw Error("singular")}
  const mat=(r,c,f=()=>0)=>({r,c,v:Array.from({length:r},(_,i)=>Array.from({length:c},(_,j)=>mod(f(i,j))))});
  const rand=(r,c)=>mat(r,c,()=>rnd(p)),eye=n=>mat(n,n,(i,j)=>Number(i===j)),unit=(r,c,a,b)=>mat(r,c,(i,j)=>Number(i===a&&j===b));
  const eq=(A,B)=>A.r===B.r&&A.c===B.c&&A.v.every((r,i)=>r.every((x,j)=>x===B.v[i][j]));
  const add=(A,B,s=1)=>{ok(A.r===B.r&&A.c===B.c,"add shape");return mat(A.r,A.c,(i,j)=>A.v[i][j]+s*B.v[i][j])};
  const scale=(A,t)=>mat(A.r,A.c,(i,j)=>t*A.v[i][j]);
  const mul=(A,B)=>{ok(A.c===B.r,"mul shape");return mat(A.r,B.c,(i,j)=>A.v[i].reduce((s,x,k)=>s+x*B.v[k][j],0))};
  const sub=(A,i,r,j,c)=>mat(r,c,(x,y)=>A.v[i+x][j+y]);
  const hcat=(A,B)=>{ok(A.r===B.r,"hcat shape");return mat(A.r,A.c+B.c,(i,j)=>j<A.c?A.v[i][j]:B.v[i][j-A.c])};
  const vcat=(A,B)=>{ok(A.c===B.c,"vcat shape");return mat(A.r+B.r,A.c,(i,j)=>i<A.r?A.v[i][j]:B.v[i-A.r][j])};
  const block=(A,B,C,D)=>vcat(hcat(A,B),hcat(C,D));
  const flat=A=>A.v.flat();
  function rref(A,n){const M=A.map(r=>r.slice());let k=0;for(let j=0;j<n&&k<M.length;j++){let i=k;while(i<M.length&&!M[i][j])i++;if(i===M.length)continue;[M[k],M[i]]=[M[i],M[k]];const t=inv(M[k][j]);M[k]=M[k].map(x=>mod(t*x));for(let i=0;i<M.length;i++)if(i!==k&&M[i][j]){const t=M[i][j];M[i]=M[i].map((x,l)=>mod(x-t*M[k][l]))}k++}return {M,k}}
  const rank=A=>rref(A.v,A.c).k;
  function inverse(A){ok(A.r===A.c,"square inverse");const n=A.r,{M,k}=rref(hcat(A,eye(n)).v,n);ok(k===n,"invertible pivot");const B=mat(n,n,(i,j)=>M[i][n+j]);ok(eq(mul(A,B),eye(n))&&eq(mul(B,A),eye(n)),"inverse certificate");return B}
  function gl(n){const L=mat(n,n,(i,j)=>i===j?1:i>j?rnd(p):0),U=mat(n,n,(i,j)=>i===j?1+rnd(p-1):i<j?rnd(p):0);return mul(L,U)}
  function derivative(A,B){
    const m=A.r,r=A.c,n=B.c,columns=[];
    for(let i=0;i<m;i++)for(let j=0;j<r;j++)columns.push(flat(mul(unit(m,r,i,j),B)));
    for(let i=0;i<r;i++)for(let j=0;j<n;j++)columns.push(flat(mul(A,unit(r,n,i,j))));
    return mat(m*n,columns.length,(i,j)=>columns[j][i]);
  }
  function gauge(A,B){
    const m=A.r,r=A.c,n=B.c,columns=[];
    for(let i=0;i<r;i++)for(let j=0;j<r;j++){const X=unit(r,r,i,j);columns.push([...flat(mul(A,X)),...flat(scale(mul(X,B),-1))])}
    return mat(m*r+r*n,r*r,(i,j)=>columns[j][i]);
  }
  function checkDifferential(A,B,a,b){
    const m=A.r,r=A.c,n=B.c,J=derivative(A,B),G=gauge(A,B),jrank=m*b+n*a-a*b,grank=r*(a+b)-a*b;
    ok(rank(A)===a&&rank(B)===b,"base rank");ok(rank(J)===jrank,"derivative rank");ok(rank(G)===grank,"gauge rank");ok(eq(mul(J,G),mat(m*n,r*r)),"gauge tangent not in kernel");
    const U=rand(m,r),V=rand(r,n),t=1+rnd(p-1);
    const actual=mul(add(A,scale(U,t)),add(B,scale(V,t)));
    const first=add(mul(U,B),mul(A,V)),pred=add(add(mul(A,B),scale(first,t)),scale(mul(U,V),mod(t*t)));
    ok(eq(actual,pred),"bilinear Taylor identity");
    const H=gl(r),Hi=inverse(H);ok(eq(mul(mul(A,H),mul(Hi,B)),mul(A,B)),"finite gauge invariance");
    const excess=r*(m+n)-jrank-grank;ok(excess===(m-a)*(r-b)+(n-b)*(r-a),"excess dimension");
    stats.derivative_checks++;stats.gauge_checks++;
    return {jacobian_rank:jrank,jacobian_nullity:r*(m+n)-jrank,gauge_orbit_tangent_dimension:grank,excess_nullity:excess};
  }
  function chart(m,n,r,a,b){
    const h=r-a,k=r-a-b,mp=m-a,np=n-b;
    // Generate arbitrary coordinates in the pivot-open chart, including zero-sized blocks.
    const P=gl(a),Q=rand(a,h),R=rand(mp,a),C=rand(a,n),V11=gl(b),V12=rand(b,np),V21=rand(k,b),W=rand(k,np),E=rand(mp,b),D2=rand(mp,k);
    const Pi=inverse(P),Vi=inverse(V11);
    const V22=add(W,mul(mul(V21,Vi),V12)),V=block(V11,V12,V21,V22);
    const D1=mul(add(E,mul(D2,V21),-1),Vi),D=hcat(D1,D2);
    const U=mul(Pi,add(C,mul(Q,V),-1)),S=add(D,mul(mul(R,Pi),Q));
    const A=block(P,Q,R,S),B=vcat(U,V);
    // Independent forward extraction from A,B.
    const PP=sub(A,0,a,0,a),QQ=sub(A,0,a,a,h),RR=sub(A,a,mp,0,a),SS=sub(A,a,mp,a,h);
    const UU=sub(B,0,a,0,n),VV=sub(B,a,h,0,n),ppi=inverse(PP);
    const CC=add(mul(PP,UU),mul(QQ,VV)),DD=add(SS,mul(mul(RR,ppi),QQ),-1);
    const v11=sub(VV,0,b,0,b),v12=sub(VV,0,b,b,np),v21=sub(VV,b,k,0,b),v22=sub(VV,b,k,b,np),vi=inverse(v11);
    const d1=sub(DD,0,mp,0,b),d2=sub(DD,0,mp,b,k);
    const EE=add(mul(d1,v11),mul(d2,v21)),WW=add(v22,mul(mul(v21,vi),v12),-1);
    ok(eq(CC,C)&&eq(DD,D)&&eq(EE,E)&&eq(WW,W)&&eq(d2,D2),"forward/inverse chart mismatch");
    const Z=mul(D2,W),low=hcat(E,add(mul(mul(E,Vi),V12),Z));
    ok(eq(mul(D,V),low),"second Schur identity");
    ok(eq(mul(A,B),vcat(C,add(mul(mul(R,Pi),C),low))),"first Schur identity");
    stats.chart_roundtrips++;
    return {A:A.v,B:B.v,C:C.v,E:E.v,D2:D2.v,W:W.v,residual_product:Z.v};
  }
  function fmtHalf(k){return k%2?`${k}/2`:String(k/2)}
  function rec(id,family,input,target,hint,evidence){rows.push({id,family,input,target,proof_hint:hint,evidence,provenance:"MathCan original synthetic MCR-11; classical reduced-rank learning geometry",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false})}
  for(let m=1;m<=4;m++)for(let n=1;n<=4;n++)for(let r=1;r<=3;r++)for(let a=0;a<=Math.min(m,r);a++)for(let b=0;b<=Math.min(n,r-a);b++){
    const A0=mat(m,r,(i,j)=>Number(i===j&&i<a)),B0=mat(r,n,(i,j)=>Number(i===a+j&&j<b)),H=gl(r),L=gl(m),N=gl(n);
    const A=mul(mul(L,A0),inverse(H)),B=mul(mul(H,B0),N);
    ok(eq(mul(A,B),mat(m,n)),"zero target base");
    const diff=checkDifferential(A,B,a,b),c=chart(m,n,r,a,b),k=r-a-b,mp=m-a,np=n-b,regular=a*n+mp*b;
    let local=null;
    if(k===0||mp===0||np===0)local={threshold:fmtHalf(regular),divergence_order:1};
    else if(k===1)local={threshold:fmtHalf(regular+Math.min(mp,np)),divergence_order:mp===np?2:1};
    if(local){ok(regular>0||k===1&&mp>0&&np>0,"zero threshold not covered");stats.local_formula_cases++;stats.orders[local.divergence_order]=(stats.orders[local.divergence_order]||0)+1}else stats.residual_rank_unknown++;
    stats.zero_strata++;stats.by_residual[k]=(stats.by_residual[k]||0)+1;
    rec(`MCR11-Z-${m}-${n}-${r}-${a}-${b}`,"zero_product_stratum",{m,n,r,a,b,field:p,base_A:A.v,base_B:B.v,pivot_chart_sample:{A:c.A,B:c.B,convention:"first a rows/columns of A and next b latent rows/first b columns of V"}},{...diff,regular_squares:regular,residual_shape:[mp,k,np],real_local_threshold:local,chart:{C:c.C,E:c.E,D2:c.D2,W:c.W,residual_product:c.residual_product}},"Split off an invertible rank-a pivot in A, then a rank-b pivot in the remaining B block. Schur complements yield independent regular coordinates and a smaller zero-product loss. The differential image is the sum of maps with rows in row(B) or columns in col(A).","finite-field exact ranks, bilinear expansion, invertible gauge invariance and forward/inverse Schur identities; real analytic formula proved separately");
  }
  for(let m=1;m<=8;m++)for(let n=1;n<=8;n++){
    const A=mat(m,1,i=>i===0?1:1+rnd(p-1)),B=mat(1,n,(_,j)=>j===0?1:1+rnd(p-1)),diff=checkDifferential(A,B,1,1);
    ok(rank(mul(A,B))===1&&diff.excess_nullity===0,"regular rank-one quotient");
    stats.rank_one_targets++;stats.local_formula_cases++;stats.orders[1]=(stats.orders[1]||0)+1;
    rec(`MCR11-R1-${m}-${n}`,"nonzero_rank_one_target",{m,n,r:1,field:p,A:A.v,B:B.v,target:mul(A,B).v},{...diff,real_local_threshold:{threshold:fmtHalf(m+n-1),divergence_order:1}},"Use a nonzero pivot of the rank-one factors to fix the scaling gauge. The product map has constant rank m+n-1 nearby; the local loss is comparable to a regular quadratic in those coordinates.","exact finite-field differential and gauge ranks, product invariance; real local constant-rank argument separate");
  }
  ok(rows.length===stats.zero_strata+stats.rank_one_targets&&new Set(rows.map(x=>x.id)).size===rows.length,"record count");
  return {rows,stats};
}
const result=generate();
for(const row of result.rows)console.log(JSON.stringify(row));
console.error(JSON.stringify(result.stats,null,2));
