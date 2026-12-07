function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}

function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d===0n)throw Error("zero denominator");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g]}

function add(a,b){return Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}

function neg(a){return [-a[0],a[1]]}

function sub(a,b){return add(a,neg(b))}

function mul(a,b){return Q(a[0]*b[0],a[1]*b[1])}

function div(a,b){return Q(a[0]*b[1],a[1]*b[0])}

function abs(a){return a[0]<0n?neg(a):a}

function le(a,b){return a[0]*b[1]<=b[0]*a[1]}

function eq(a,b){return a[0]===b[0]&&a[1]===b[1]}

function lt(a,b){return le(a,b)&&!eq(a,b)}

function max(a,b){return le(a,b)?b:a}

function sum(a){return a.reduce(add,Q(0))}

function show(a){return a[1]===1n?a[0].toString():`${a[0]}/${a[1]}`}

function mat(n,f){return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)))}

function eye(n){return mat(n,(i,j)=>Q(i===j?1:0))}

function shape(a,n){return Array.isArray(a)&&a.length===n&&n>0&&n<=16&&a.every(r=>Array.isArray(r)&&r.length===n)}

function mm(a,b){return mat(a.length,(i,j)=>sum(a[i].map((x,k)=>mul(x,b[k][j]))))}

function msub(a,b){return mat(a.length,(i,j)=>sub(a[i][j],b[i][j]))}

function transpose(a){return mat(a.length,(i,j)=>a[j][i])}

function mv(a,x){return a.map(r=>sum(r.map((v,j)=>mul(v,x[j]))))}

function vsub(a,b){return a.map((x,i)=>sub(x,b[i]))}

function vadd(a,b){return a.map((x,i)=>add(x,b[i]))}

function norm(a,w=a.map(()=>Q(1))){return a.map((r,i)=>div(sum(r.map((v,j)=>mul(abs(v),w[j]))),w[i])).reduce(max,Q(0))}

function vnorm(x,w=x.map(()=>Q(1))){return x.map((v,i)=>div(abs(v),w[i])).reduce(max,Q(0))}

function meq(a,b){return a.every((r,i)=>r.every((x,j)=>eq(x,b[i][j])))}

function inverse(a){
 const n=a.length, I=eye(n), rows=a.map((r,i)=>r.concat(I[i]));
 for(let j=0;j<n;j++){
  const k=rows.findIndex((r,i)=>i>=j&&r[j][0]!==0n);if(k<0)return null;
  [rows[j],rows[k]]=[rows[k],rows[j]];
  const p=rows[j][j];rows[j]=rows[j].map(x=>div(x,p));
  for(let i=0;i<n;i++)if(i!==j){const v=rows[i][j];rows[i]=rows[i].map((x,l)=>sub(x,mul(v,rows[j][l])))}
 }
 return rows.map(r=>r.slice(n));
}

function checkInv(A,B,eta){
 if(!shape(A,A.length)||!shape(B,A.length)||lt(eta,Q(0))||!lt(eta,Q(1)))return null;
 if(!le(norm(msub(eye(A.length),mm(B,A))),eta))return null;
 return div(mul(eta,norm(B)),sub(Q(1),eta));
}

function ldl(A){
 const n=A.length,L=eye(n),D=[];
 for(let j=0;j<n;j++){
  const d=sub(A[j][j],sum(D.map((v,k)=>mul(mul(L[j][k],L[j][k]),v))));
  if(!lt(Q(0),d))return null;D.push(d);
  for(let i=j+1;i<n;i++)L[i][j]=div(sub(A[i][j],sum(D.slice(0,j).map((v,k)=>mul(mul(L[i][k],L[j][k]),v)))),d);
 }
 return {L,D};
}

function checkSPD(A,c){
 if(!c||!shape(A,A.length)||!shape(c.L,A.length)||c.D.length!==A.length)return false;
 const n=A.length;
 if(!c.D.every(d=>lt(Q(0),d))||!c.L.every((r,i)=>r.every((v,j)=>j<i||eq(v,Q(j===i?1:0)))))return false;
 return meq(A,mm(mm(c.L,mat(n,(i,j)=>i===j?c.D[i]:Q(0))),transpose(c.L)));
}

function shift(A,t){return mat(A.length,(i,j)=>i===j?sub(A[i][j],t):A[i][j])}

function upperShift(A,t){return mat(A.length,(i,j)=>sub(i===j?t:Q(0),A[i][j]))}

function checkSpectrum(A,lo,hi,c,d){return lt(Q(0),lo)&&lt(lo,hi)&&checkSPD(shift(A,lo),c)&&checkSPD(upperShift(A,hi),d)}

function compose(A,b,k){
 let P=eye(A.length),v=b.map(()=>Q(0));
 for(let i=0;i<k;i++){P=mm(A,P);v=vadd(mv(A,v),b)}
 return {P,v};
}

function checkAffine(A,b,c,w,k,q,R){
 if(!shape(A,A.length)||b.length!==A.length||c.length!==A.length||w.length!==A.length||
 !w.every(x=>lt(Q(0),x))||!Number.isInteger(k)||k<1||k>32||lt(q,Q(0))||!lt(q,Q(1))||lt(R,Q(0)))return false;
 const {P,v}=compose(A,b,k),r=vnorm(vsub(vadd(mv(P,c),v),c),w);
 return le(norm(P,w),q)&&le(r,mul(sub(Q(1),q),R));
}

function poly(a,b,c,x,y){return [mul(a,y),add(mul(b,x),mul(c,mul(mul(x,x),x)))]}

function nonlinBound(a,b,c,R){
 const ab=abs(mul(a,b)), ac=abs(mul(a,c)), ca3=abs(mul(c,mul(mul(a,a),a))), r2=mul(R,R);
 return max(add(ab,mul(Q(3),mul(ac,r2))),add(ab,mul(Q(3),mul(ca3,r2))));
}

function checkNonlin(a,b,c,R,q){return lt(Q(0),R)&&le(Q(0),q)&&lt(q,Q(1))&&le(nonlinBound(a,b,c,R),q)}

function assert(b,msg){if(!b)throw Error(msg)}

function run(){
 let state=20261207n;
 const rnd=n=>{state=(1664525n*state+1013904223n)%4294967296n;return Number(state%BigInt(n))};
 let inv=0,invbad=0,nonzero=0,spd=0,spdbad=0,gershFail=0,affine=0,affbad=0,weighted=0,nonlin=0,nonbad=0,grid=0;
 const depths={},records=[];
 for(let t=0;t<64;t++){
   const n=2+t%4,E=mat(n,()=>Q(rnd(7)-3,32)),A=mat(n,(i,j)=>add(eye(n)[i][j],E[i][j])),B=msub(eye(n),E);
   const eta=norm(msub(eye(n),mm(B,A))),bound=checkInv(A,B,eta),I=inverse(A);
   assert(bound!==null&&I&&meq(mm(A,I),eye(n))&&meq(mm(I,A),eye(n))&&le(norm(msub(I,B)),bound),"inverse oracle");
   if(eta[0])nonzero++;
   inv++;
   assert(checkInv(A,B,sub(eta,Q(1,1048576)))===null,"understated inverse defect");invbad++;
   assert(checkInv(A,mat(n,()=>Q(0)),Q(1))===null,"singular candidate");invbad++;
   const v=Array.from({length:n},()=>Q(2+rnd(4)));
   const H=mat(n,(i,j)=>add(mul(v[i],v[j]),Q(i===j?1:0)));
   const lo=Q(1,2),hi=add(sum(v.map(x=>mul(x,x))),Q(3,2)),C=ldl(shift(H,lo)),D=ldl(upperShift(H,hi));
   assert(checkSpectrum(H,lo,hi,C,D),"spectral certificate");spd++;
   if(H.some((r,i)=>!lt(Q(0),sub(r[i],sum(r.map((x,j)=>i===j?Q(0):abs(x)))))))gershFail++;
   assert(!checkSpectrum(H,lo,hi,{L:C.L,D:C.D.map((d,i)=>i?d:neg(d))},D),"negative pivot");spdbad++;
   assert(!checkSpectrum(H,lo,hi,{L:C.L,D:C.D.map((d,i)=>i?d:add(d,Q(1,64)))},D),"false reconstruction");spdbad++;
   const r=Q(1+(t%3),4),s=Q(1+rnd(3)),P=[[r,s],[Q(0),r]];
   const fixed=[Q(1),Q(-1)],bias=vsub(fixed,mv(P,fixed)),center=[Q(0),Q(0)],w=[Q(1),Q(1)];
   let k=1,q=norm(P);
   assert(!lt(q,Q(1)),"expected transient expansion");
   while(!lt(q,Q(1))&&k<32){k++;q=norm(compose(P,bias,k).P)}
   assert(lt(q,Q(1)),"no finite contraction");
   const cv=compose(P,bias,k),res=vnorm(vsub(vadd(mv(cv.P,center),cv.v),center));
   const R=div(res,sub(Q(1),q));
   assert(checkAffine(P,bias,center,w,k,q,R)&&le(vnorm(vsub(fixed,center)),R),"affine contraction");
   assert(meq(mm(msub(eye(2),P),inverse(msub(eye(2),P))),eye(2)),"fixed oracle inverse");
   assert(mv(inverse(msub(eye(2),P)),bias).every((x,i)=>eq(x,fixed[i])),"fixed oracle");
   affine++;depths[k]=(depths[k]||0)+1;
   assert(!checkAffine(P,bias,center,w,k,sub(q,Q(1,2n**64n)),R),"understated q");affbad++;
   assert(!checkAffine(P,bias,center,w,k,q,sub(R,Q(1,2n**64n))),"understated radius");affbad++;
   const W=[Q(16),Q(1)],qw=norm(P,W),rw=div(vnorm(bias,W),sub(Q(1),qw));
   assert(checkAffine(P,bias,center,W,1,qw,rw)&&le(vnorm(fixed,W),rw),"weighted one-step");weighted++;
   const aa=Q(2+t%2),bb=Q(1+t%2,8),cc=Q(1+rnd(4),2048),RR=Q(1),qq=nonlinBound(aa,bb,cc,RR);
   assert(checkNonlin(aa,bb,cc,RR,qq),"two-step polynomial");nonlin++;
   assert(!checkNonlin(aa,bb,cc,RR,sub(qq,Q(1,1048576))),"understated nonlinear q");nonbad++;
   assert(!checkNonlin(aa,bb,Q(1),RR,Q(99,100)),"oversized cubic");nonbad++;
   // Independent evaluation of F(F(z)) on a fixed rational lattice; finite sanity check, not a derivative proof.
   for(let i=-4;i<=4;i++)for(let j=-4;j<=4;j++){
    const z=[Q(i,4),Q(j,4)],p=poly(aa,bb,cc,...z),p2=poly(aa,bb,cc,...p);
    assert(le(vnorm(p2),mul(qq,vnorm(z))),"nonlinear radial sample");
    assert(le(abs(p[0]),aa)&&le(abs(p[1]),add(bb,cc)),"phase envelope");
    grid++;
   }
   if(t===0||t===63)records.push({n,eta:show(eta),inverse_bound:show(bound),actual_inverse_error:show(norm(msub(I,B))),affine_r:show(r),affine_s:show(s),depth:k,q:show(q),R:show(R),weighted_q:show(qw),nonlinear:{a:show(aa),b:show(bb),c:show(cc),q2:show(qq)}})
 }
 const A=[[Q(1,1024),Q(0)],[Q(0),Q(1)]],B=eye(2),eta=Q(1023,1024);
 assert(eq(checkInv(A,B,eta),Q(1023))&&eq(norm(msub(inverse(A),B)),Q(1023)),"near singular tightness");
 assert(checkInv([[Q(0)]],[[Q(1)]],Q(1023,1024))===null,"singular A");
 // Explicit nonlinear demonstration F(x,y)=(2y,x/4+x^3/64).
 const example=nonlinBound(Q(2),Q(1,4),Q(1,64),Q(1));
 assert(eq(example,Q(7,8)),"example q");
 return {schema:"cert-num-02-dyn-01-v1",seed:20261207,inverse:{accepted:inv,mutants_rejected:invbad,nonzero_defects:nonzero,near_singular_tight_bound:"1023"},spectral:{accepted:spd,mutants_rejected:spdbad,gershgorin_positive_lower_failed:gershFail},affine:{unweighted_one_step_contracts:0,multistep_certified:affine,weighted_one_step_certified:weighted,mutants_rejected:affbad,minimum_depth_histogram:depths},nonlinear:{two_step_certified:nonlin,mutants_rejected:nonbad,grid_radial_and_phase_checks:grid,explicit_example_q2:show(example)},examples:records,scope:"exact rational synthetic reference; no native network, FloatLib or Lean execution in this receipt",qpu_seconds:0}
}

console.log(JSON.stringify(run(),null,2));
