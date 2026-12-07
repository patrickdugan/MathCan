// Node >=18. Exact finite replay; JSONL stdout, receipt stderr.
function generate(){
 const rows=[],stats={assertions:0,jordan_pairs:0,jordan_resonant:0,jordan_zero_pairs:0,local_nonsemisimple:0,noncommuting_series:0,commuting_controls:0,nonzero_commutators:0,heisenberg_controls:0,observation_cases:0,full_observation_rank:0,subset_checks:0,submodularity_checks:0,scalar_recurrence:0,characteristic_cancellation:0,monomial_recurrence:0,mutations:0};
 const ok=(v,m)=>{stats.assertions++;if(!v)throw Error(m)};
 const p=97,mod=x=>((x%p)+p)%p;let seed=0x4d435219;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const mat=(r,c,f=()=>0)=>({r,c,v:Array.from({length:r},(_,i)=>Array.from({length:c},(_,j)=>mod(f(i,j))))});
 const Z=(r,c)=>mat(r,c),I=n=>mat(n,n,(i,j)=>Number(i===j)),unit=(r,c,a,b)=>mat(r,c,(i,j)=>Number(i===a&&j===b)),random=(r,c)=>mat(r,c,()=>rnd(p));
 const flat=A=>A.v.flat(),eq=(A,B)=>A.r===B.r&&A.c===B.c&&flat(A).every((x,i)=>x===flat(B)[i]);
 const add=(A,B,s=1)=>mat(A.r,A.c,(i,j)=>A.v[i][j]+s*B.v[i][j]);
 const scale=(A,s)=>mat(A.r,A.c,(i,j)=>A.v[i][j]*s);
 const mul=(A,B)=>{ok(A.c===B.r,"matrix shape");return mat(A.r,B.c,(i,j)=>A.v[i].reduce((s,x,l)=>mod(s+x*B.v[l][j]),0))};
 function spow(a,k){let s=1;for(let i=0;i<k;i++)s=mod(s*a);return s}
 const inv=x=>{ok(mod(x)!==0,"nonzero inverse");return spow(x,p-2)};
 const pow=(A,k)=>{let Q=I(A.r);for(let j=0;j<k;j++)Q=mul(Q,A);return Q};
 function rref(A,n){const M=A.map(r=>r.slice()),piv=[];let k=0;for(let j=0;j<n&&k<M.length;j++){let i=k;while(i<M.length&&!M[i][j])i++;if(i===M.length)continue;[M[k],M[i]]=[M[i],M[k]];const u=inv(M[k][j]);M[k]=M[k].map(x=>mod(u*x));for(let i=0;i<M.length;i++)if(i!==k&&M[i][j]){const u=M[i][j];M[i]=M[i].map((x,l)=>mod(x-u*M[k][l]))}piv.push(j);k++}return {M,piv}}
 const rank=(A,n)=>rref(A,n).piv.length;
 function kernel(A,n){const {M,piv}=rref(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!piv.includes(i)).map(j=>{const v=Array(n).fill(0);v[j]=1;for(let k=0;k<piv.length;k++)v[piv[k]]=mod(-M[k][j]);return v})}
 function gl(n){return mul(mat(n,n,(i,j)=>i===j?1:i>j?rnd(p):0),mat(n,n,(i,j)=>i===j?1+rnd(p-1):i<j?rnd(p):0))}
 function inverse(A){const n=A.r,{M,piv}=rref(A.v.map((r,i)=>[...r,...I(n).v[i]]),n);ok(piv.length===n,"inverse rank");const B=mat(n,n,(i,j)=>M[i][n+j]);ok(eq(mul(A,B),I(n))&&eq(mul(B,A),I(n)),"inverse witness");return B}
 const jordan=(n,x)=>mat(n,n,(i,j)=>i===j?x:j===i+1?1:0);
 const blockdiag=(A,B)=>mat(A.r+B.r,A.c+B.c,(i,j)=>i<A.r&&j<A.c?A.v[i][j]:i>=A.r&&j>=A.c?B.v[i-A.r][j-A.c]:0);
 function lin(m,n,dim,f){const cols=[];for(let i=0;i<m;i++)for(let j=0;j<n;j++)cols.push(flat(f(unit(m,n,i,j))));return Array.from({length:dim},(_,i)=>cols.map(c=>c[i]))}
 function dp(A,B,k,H){let X=Z(A.r,B.c);for(let j=0;j<k;j++)X=add(X,mul(mul(pow(A,j),H),pow(B,k-1-j)));return X}
 const rec=(id,family,input,target,proof_hint,evidence)=>rows.push({id,family,input,target,proof_hint,evidence,provenance:"MathCan original synthetic MCR-15–19; recurrent mathematics",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false});
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),q=(a,b=1)=>{const g=gcd(a,b);return [a/g,b/g]},fmt=x=>x[1]===1?String(x[0]):x.join("/"),cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],plus=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),times=(a,b)=>q(a[0]*b[0],a[1]*b[1]);
 // MCR-15: rectangular Jordan block derivative, including zero blocks.
 for(let s=1;s<=3;s++)for(let t=1;t<=3;t++)for(let k=2;k<=6;k++)for(let mode=0;mode<5;mode++){
   const [mu,nu]=[[1,1],[1,-1],[1,2],[0,1],[0,0]][mode];
   if(mode===4&&k<Math.max(s,t))continue;
   const A=jordan(s,mu),B=jordan(t,nu),D=lin(s,t,s*t,H=>dp(A,B,k,H));
   const resonant=mu!==nu&&mu**k===nu**k;
   ok((spow(mu,k)===spow(nu,k))===(mu**k===nu**k),"unexpected modular spectral collision");
   const want=mu===0&&nu===0?Math.max(s+t-k,0):resonant?s*t-Math.min(s,t):s*t;
   ok(rank(D,s*t)===want,"Jordan pair rank");
   const nulls=kernel(D,s*t);ok(nulls.length===s*t-want,"kernel dimension");
   const H=random(s,t),v=flat(H),y=D.map(row=>mod(row.reduce((a,x,i)=>a+x*v[i],0)));
   ok(y.every((x,i)=>x===flat(dp(A,B,k,H))[i]),"linear replay");
   let witness=null;
   if(resonant){
     const M=pow(A,k),N=pow(B,k),Syl=lin(s,t,s*t,H=>add(mul(M,H),mul(H,N),-1)),ks=kernel(Syl,s*t);
     ok(ks.length===Math.min(s,t),"Sylvester kernel");
     const X=mat(s,t,(i,j)=>ks[0][i*t+j]),base=blockdiag(A,B),d=s+t,G=add(I(d),mat(d,d,(i,j)=>i<s&&j>=s?X.v[i][j-s]:0)),Gi=inverse(G),C=mul(mul(G,base),Gi);
     ok(!eq(C,base)&&eq(pow(C,k),pow(base,k)),"exact resonant conjugation");
     witness={intertwiner:X.v,conjugate:C.v};stats.jordan_resonant++;
   }
   if(mode===4)stats.jordan_zero_pairs++;
   stats.jordan_pairs++;
   rec(`MCR15-P-${s}-${t}-${k}-${mode}`,"nonsemisimple_jordan_pair",{s,t,k,eigenvalues:[mu,nu],field:p,blocks:[A.v,B.v],perturbation:H.v},{jacobian_rank:want,kernel_dimension:nulls.length,kernel_basis:nulls,derivative:dp(A,B,k,H).v,resonant_conjugation:witness},"Use the polynomial divided difference in commuting left/right Jordan operators. A nonzero constant term gives invertibility. At distinct nonzero resonant eigenvalues the denominator is invertible; the numerator is a Sylvester map between powered Jordan blocks. Two nilpotent blocks use the earlier diagonal count.","exact modular rank, kernel, derivative and resonant conjugation checks; real theorem separate");
 }
 for(let s=1;s<=3;s++)for(let t=1;t<=3;t++)for(const k of [2,3,4,5]){
   const B=blockdiag(jordan(s,1),jordan(t,-1)),d=s+t,L=d*d-(k%2?0:2*Math.min(s,t)),J=lin(d,d,d*d,H=>dp(B,B,k,H));
   ok(rank(J,d*d)===L,"full nonsemisimple rank");
   stats.local_nonsemisimple++;
   rec(`MCR15-L-${s}-${t}-${k}`,"nonsemisimple_power_local",{s,t,k,field:p,B:B.v,real_spectral_type:"Jordan blocks at +1 and -1"},{jacobian_rank:L,real_local_threshold:fmt(q(L,2)),divergence_order:1,resonant_orbit_dimension:d*d-L},"At invertible B, construct an exact-fit submanifold by conjugations commuting with B^k across distinct resonant root blocks. Its tangent dimension equals the full derivative kernel; the inverse function theorem gives regular transverse squared loss.","exact modular derivative rank; local analytic proof separate");
 }
 // MCR-16: exact truncated noncommutative exponentials/logarithms.
 const order=3;
 function series(d){return Array.from({length:order+1},()=>Z(d,d))}
 function conv(A,B){const C=series(A[0].r);for(let i=0;i<=order;i++)for(let j=0;i+j<=order;j++)C[i+j]=add(C[i+j],mul(A[i],B[j]));return C}
 function exp(A){const d=A.r,C=series(d);let f=1;for(let i=0;i<=order;i++){if(i)f=mod(f*i);C[i]=scale(pow(A,i),inv(f))}return C}
 function log(A){const d=A[0].r,T=A.map(x=>x);T[0]=add(T[0],I(d),-1);const C=series(d);let P=series(d);P[0]=I(d);for(let i=1;i<=order;i++){P=conv(P,T);for(let j=0;j<=order;j++)C[j]=add(C[j],scale(P[j],(i%2?1:-1)*inv(i)))}return C}
 const br=(A,B)=>add(mul(A,B),mul(B,A),-1),sameSeries=(A,B)=>A.every((x,i)=>eq(x,B[i]));
 for(let d=2;d<=4;d++)for(let i=0;i<16;i++){
   let X=random(d,d),Y=random(d,d);
   if(i%4===0)Y=add(scale(X,2),I(d));
   if(i%4===1&&d>=3){X=unit(d,d,0,1);Y=unit(d,d,1,2)}
   const C=br(X,Y),Cx=br(X,C),Cy=br(Y,C),isComm=eq(C,Z(d,d)),central=eq(Cx,Z(d,d))&&eq(Cy,Z(d,d));
   const XY=conv(exp(X),exp(Y)),YX=conv(exp(Y),exp(X)),BCH=log(XY),want=[Z(d,d),add(X,Y),scale(C,inv(2)),scale(add(Cx,Cy,-1),inv(12))];
   ok(sameSeries(BCH,want),"BCH cubic");
   ok(eq(add(XY[2],YX[2],-1),C),"order-two layer difference");
   const K=log(conv(conv(conv(exp(X),exp(Y)),exp(scale(X,-1))),exp(scale(Y,-1))));
   ok(eq(K[1],Z(d,d))&&eq(K[2],C)&&eq(K[3],scale(add(Cx,Cy),inv(2))),"group commutator cubic");
   const half=exp(scale(X,inv(2))),S=log(conv(conv(half,exp(Y)),half));
   const cubic=add(scale(Cx,-inv(24)),scale(Cy,-inv(12)));
   ok(eq(S[1],add(X,Y))&&eq(S[2],Z(d,d))&&eq(S[3],cubic),"symmetric splitting cubic");
   if(isComm){ok(sameSeries(XY,YX),"commuting control");stats.commuting_controls++}else stats.nonzero_commutators++;
   if(central&&!isComm){ok(eq(BCH[3],Z(d,d))&&eq(K[3],Z(d,d)),"central commutator control");stats.heisenberg_controls++}
   stats.noncommuting_series++;
   rec(`MCR16-${d}-${i+1}`,"noncommuting_layer_series",{dimension:d,field:p,X:X.v,Y:Y.v,truncation_degree:3},{commutator:C.v,nested_X:Cx.v,nested_Y:Cy.v,commuting:isComm,central_commutator:central,bch_coefficients:BCH.map(a=>a.v),group_commutator_log:K.map(a=>a.v),symmetric_split_log:S.map(a=>a.v)},"Expand formal exp and log in the truncated associative matrix algebra. Collect degree-two commutators and degree-three nested commutators; the symmetric split cancels its degree-two term.","exact modular truncated power-series multiplication, compared to explicit bracket identities");
 }
 // MCR-17: time-dependent gauge, observation ranks and minimal sensor subsets.
 const pop=x=>{let n=0;while(x){n+=x&1;x>>=1}return n};
 for(let d=2;d<=5;d++)for(let i=0;i<16;i++){
   const L=3+i%4,As=Array.from({length:L},()=>gl(d)),Gs=[I(d),...Array.from({length:L-1},()=>gl(d)),I(d)];
   if(i%4===0)for(let j=1;j<L;j++)Gs[j]=I(d);
   if(i%4===1){for(let j=1;j<L;j++)Gs[j]=I(d);Gs[1]=add(I(d),unit(d,d,0,1))}
   const Bs=As.map((A,j)=>mul(mul(Gs[j+1],A),inverse(Gs[j])));
   let P=I(d),Q=I(d);const sensors=[],diffs=[],Ps=[],Qs=[];
   for(let j=0;j<L;j++){P=mul(As[j],P);Q=mul(Bs[j],Q);ok(eq(Q,mul(Gs[j+1],P)),"trajectory gauge");
     Ps.push(P.v);Qs.push(Q.v);
     if(j<L-1){const C=i%3===0?I(d):mat(1,d,(_,a)=>i%3===1?Number(a===j%d):rnd(p));sensors.push(C.v);diffs.push(mul(C,add(Q,P,-1)).v)}
   }
   ok(eq(P,Q),"terminal equality");
   const n=diffs.length,all=(1<<n)-1,stack=mask=>diffs.flatMap((r,j)=>mask&(1<<j)?r:[]),rs=Array.from({length:all+1},(_,mask)=>rank(stack(mask),d));
   for(let a=0;a<=all;a++)for(let b=0;b<=all;b++){
     ok(rs[a]+rs[b]>=rs[a|b]+rs[a&b],"rank submodularity");stats.submodularity_checks++;
     if((a&b)===a)ok(rs[a]<=rs[b],"rank monotonicity");
   }
   const best=rs.map((r,m)=>r===rs[all]?m:-1).filter(x=>x>=0),minSize=Math.min(...best.map(pop)),minimal=best.filter(m=>pop(m)===minSize);
   const kernelAll=kernel(stack(all),d);ok(kernelAll.length===d-rs[all],"observation kernel dimension");
   for(const v of kernelAll)ok(stack(all).every(row=>mod(row.reduce((s,x,j)=>s+x*v[j],0))===0),"ambiguity witness");
   let greedy=0;while(rs[greedy]<rs[all]){let bestJ=-1,bestGain=0;for(let j=0;j<n;j++)if(!(greedy&(1<<j))&&rs[greedy|1<<j]-rs[greedy]>bestGain){bestJ=j;bestGain=rs[greedy|1<<j]-rs[greedy]}ok(bestJ>=0,"greedy stuck");greedy|=1<<bestJ}
   ok(pop(greedy)>=minSize,"greedy below exact optimum");
   stats.subset_checks+=rs.length;stats.observation_cases++;if(rs[all]===d)stats.full_observation_rank++;
   rec(`MCR17-${d}-${i+1}`,"intermediate_gauge_observation",{d,L,field:p,A:As.map(x=>x.v),B:Bs.map(x=>x.v),gauge:Gs.map(x=>x.v),sensors},{terminal_map:P.v,intermediate_A:Ps,intermediate_B:Qs,observation_difference_rows:diffs,subset_ranks:rs,full_observation_rank:rs[all],ambiguous_dimension:d-rs[all],ambiguity_basis:kernelAll,minimal_sensor_count_for_full_available_rank:minSize,optimal_sensor_masks:minimal,greedy_sensor_mask:greedy},"Time-dependent conjugations telescope at the terminal step. A stacked observation-difference matrix determines indistinguishable inputs. Rank of stacked row spaces is monotone submodular. Enumerate sensor subsets for exact minimum size.","exact modular trajectories, rank and nullspace, exhaustive subset and submodularity checks");
 }
 // MCR-18: scalar parabolic and superattracting recurrence, exact truncated integer series.
 function mulPoly(A,B,n){const C=Array(n+1).fill(0n);for(let i=0;i<A.length&&i<=n;i++)for(let j=0;j<B.length&&i+j<=n;j++)C[i+j]+=A[i]*B[j];return C}
 function comp(F,G,n){let P=Array(n+1).fill(0n);P[0]=1n;const C=Array(n+1).fill(0n);for(let i=0;i<F.length;i++){if(F[i])for(let j=0;j<=n;j++)C[j]+=F[i]*P[j];P=mulPoly(P,G,n)}return C}
 const serial=a=>a.map(String);
 for(let a=2;a<=5;a++)for(let k=2;k<=7;k++)for(let c of [-2,1,3]){
   const n=a+2,F=Array(n+1).fill(0n);F[1]=1n;F[a]=BigInt(c);F[a+1]=1n;
   let G=Array(n+1).fill(0n);G[1]=1n;for(let j=0;j<k;j++)G=comp(F,G,n);
   ok(G[1]===1n&&G.slice(2,a).every(x=>!x)&&G[a]===BigInt(k*c),"parabolic leading term");
   const reductions={};for(const prime of [2,3,5,7]){const v=G.map(x=>Number((x%BigInt(prime)+BigInt(prime))%BigInt(prime)));v[1]=(v[1]+prime-1)%prime;const first=v.findIndex(x=>x!==0);ok(first===a||first>a||first<0,"unexpected lower term");ok((first!==a)===(k*c%prime===0),"characteristic cancellation criterion");if(first!==a)stats.characteristic_cancellation++;reductions[prime]={first_nonzero_order:first<0?null:first,coefficients:v}}
   stats.scalar_recurrence++;
   rec(`MCR18-S-${a}-${k}-${c}`,"nonlinear_scalar_recurrence",{a,k,c,coefficients:serial(F),truncation:n},{iterated_coefficients:serial(G),leading_displacement_order:a,leading_coefficient:k*c,real_local_threshold:fmt(q(1,2*a)),divergence_order:1,modular_displacement:reductions},"For tangent-to-identity f=x+c*x^a+O(x^(a+1)), induction adds the degree-a coefficient on each composition. Over characteristic zero the squared displacement has local threshold 1/(2a). In finite characteristic the coefficient can cancel.","exact BigInt truncated polynomial composition, reduction mod primes");
 }
 for(let a=1;a<=3;a++)for(let p0=2;p0<=3;p0++)for(let q0=1;q0<=3;q0++)for(let k=2;k<=5;k++){
   let P=1,Q=1,A=0;for(let j=0;j<k;j++){A=a*P+q0*A;P*=p0;Q*=q0}
   const want=a*Array.from({length:k},(_,j)=>p0**j*q0**(k-1-j)).reduce((s,x)=>s+x,0);ok(A===want&&P===p0**k&&Q===q0**k,"monomial recurrence");
   const x0=q(1,2*P),x1=q(1,2*A),y0=cmp(x0,x1)>=0?q(0):q(P-A,2*P*Q);
   const opts=[{point:[x0,y0],cost:plus(x0,y0)}];if(cmp(x1,x0)>0)opts.push({point:[x1,q(0)],cost:x1});
   const best=opts.map(o=>o.cost).reduce((a,b)=>cmp(a,b)<=0?a:b),ties=opts.filter(o=>cmp(o.cost,best)===0).length;
   // independent normalized-ray check of 2D Newton formula; endpoints and crossing.
   const cand=[q(0),q(1)];if(P>A)cand.push(q(Q,P-A+Q));let lam=null;
   for(const w of cand){const v1=times(q(2*P),w),v2=plus(times(q(2*A),w),times(q(2*Q),q(w[1]-w[0],w[1]))),v=cmp(v1,v2)<=0?v1:v2;if(v[0]){const r=q(v[1],v[0]);lam=lam===null||cmp(r,lam)<0?r:lam}}
   ok(lam!==null&&cmp(lam,best)===0,"Newton ray/LP agreement");
   ok(ties===((A===Q&&P>A)?2:1),"critical order");
   stats.monomial_recurrence++;
   rec(`MCR18-M-${a}-${p0}-${q0}-${k}`,"nonlinear_monomial_recurrence",{a,p:p0,q:q0,k,recurrence:"F(x,y)=(x^p,x^a*y^q)",domain:"positive unit square"},{iterated_exponents:[P,A,Q],full_squared_loss_threshold:fmt(best),divergence_order:ties,optimal_rays:opts.filter(o=>cmp(o.cost,best)===0).map(o=>o.point.map(fmt)),y_only_threshold:fmt(q(1,2*Math.max(A,Q))),y_only_order:A===Q?2:1},"Compose monomial exponents by a triangular integer matrix. Apply positive Newton LP to x^(2P)+x^(2A)*y^(2Q); the critical optimal face dimension determines the order. For y-only loss the two radial factors separate.","exact integer recurrence, geometric sum and rational LP/normalized ray comparison");
 }
 // MCR-19: literal counterexamples and corrected closed arithmetic claims.
 for(let i=0;i<8;i++){
   const s=2+i%3,t=1+i%4,k=2+2*(i%3),want=s*t-Math.min(s,t);
   ok(want!==s*t,"mutation should fail");
   rec(`MCR19-J-${i+1}`,"recurrent_mutation_control",{kind:"resonance_rank",s,t,k,mu:1,nu:-1,mutated_claim:"rank=s*t even for distinct resonant nonzero eigenvalues"},{correct:want,incorrect:s*t,lean_case:`jordan${i+1}`},"Subtract the nonzero Sylvester-kernel dimension. The closed certificate concerns rank-formula arithmetic; actual ranks are tested separately in MCR-15.","integer counterexample to the formula mutation");stats.mutations++;
   const h=2+i%3,kk=h*(1+Math.floor(i/3))+1;
   ok(Math.floor(kk/h)!==Math.ceil(kk/h),"jet mutation");
   rec(`MCR19-E-${i+1}`,"recurrent_mutation_control",{kind:"jet_order",h,k:kk,mutated_claim:"first generic jet order is ceil(k/h)"},{correct:Math.floor(kk/h),incorrect:Math.ceil(kk/h),lean_case:`jet${i+1}`},"Use the maximal nilpotent runs between perturbation factors. The cyclic closing direction attains the floor.","integer counterexample to the exponent mutation");stats.mutations++;
   const x=i+1,y=2*i+1,C=mul(scale(unit(2,2,0,1),x),scale(unit(2,2,1,0),y)),D=mul(scale(unit(2,2,1,0),y),scale(unit(2,2,0,1),x));
   ok(C.v[0][0]!==D.v[0][0],"noncommuting mutation");
   rec(`MCR19-C-${i+1}`,"recurrent_mutation_control",{kind:"commuting_layers",x,y,mutated_claim:"XY=YX for off-diagonal elementary matrices"},{XY00:x*y,YX00:0,lean_case:`commutator${i+1}`},"Multiply the two elementary matrices in both orders; the top-left entry differs.","explicit integer elementary-matrix counterexample");stats.mutations++;
   const u=i+1,g=i+2;ok(g*u!==u&&g*u!==0,"observation mutation");
   rec(`MCR19-O-${i+1}`,"recurrent_mutation_control",{kind:"terminal_observation",u,g,mutated_claim:"two equal terminal products force equal intermediate states",A:[1,1],B:[g,`1/${g}`]},{terminal_A:u,terminal_B:u,intermediate_A:u,intermediate_B:g*u,lean_case:`observation${i+1}`},"Use two scalar layers with reciprocal gauge factors. The cleared-denominator terminal identity and unequal intermediate values give a witness.","exact integer cleared-denominator counterexample");stats.mutations++;
   const c=i+1,n=i+2;ok(n*c!==c,"nonlinear mutation");
   rec(`MCR19-N-${i+1}`,"recurrent_mutation_control",{kind:"parabolic_coefficient",c,k:n,mutated_claim:"degree-a coefficient remains c after k iterations"},{correct:n*c,incorrect:c,lean_case:`parabolic${i+1}`},"Iterate the degree-a coefficient recurrence by addition; characteristic zero gives k*c.","integer counterexample to the coefficient mutation");stats.mutations++;
 }
 ok(new Set(rows.map(r=>r.id)).size===rows.length,"duplicate id");
 return {rows,stats};
}
const result=generate();
for(const row of result.rows)console.log(JSON.stringify(row));
console.error(JSON.stringify(result.stats,null,2));
