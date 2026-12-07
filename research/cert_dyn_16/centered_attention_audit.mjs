function abs(x){return x<0n?-x:x}

function sum(xs){return xs.reduce((a,b)=>a+b,0n)}

function dot(a,b){return sum(a.map((x,i)=>x*b[i]))}

function mv(A,x){return A.map(row=>dot(row,x))}

function range(xs){return xs.reduce((a,b)=>a>b?a:b)-xs.reduce((a,b)=>a<b?a:b)}

function run(){
 let seed=20261207n;
 const rng=()=>seed=(1664525n*seed+1013904223n)%(1n<<32n);
 const signed=()=>rng()%17n-8n;
 let cases=0, momentChecks=0, curvatureChecks=0, transportChecks=0, constantChecks=0;
 for(let t=0;t<128;t++){
  const n=3+t%5,d=2+t%3,h=2+t%2,q=t%n;
  const w=Array.from({length:n},()=>1n+rng()%15n),W=sum(w);
  const X=Array.from({length:n},()=>Array.from({length:d},signed));
  const delta=Array.from({length:n},()=>Array.from({length:d},()=>rng()%5n-2n));
  const Q=Array.from({length:h},()=>Array.from({length:d},signed));
  const K=Array.from({length:h},()=>Array.from({length:d},signed));
  const c=Array.from({length:d},signed),V=Array.from({length:d},signed);
  const q0=mv(Q,X[q]),dq=mv(Q,delta[q]);
  const k0=X.map(x=>mv(K,x)),dk=delta.map(x=>mv(K,x));
  const v0=X.map(x=>dot(V,x)),dv=delta.map(x=>dot(V,x));
  const vl=sum(w.map((x,i)=>x*v0[i]));
  const alpha=w.map((x,i)=>x*(W*v0[i]-vl)); // /W^2
  const dsLinear=k0.map((x,i)=>dot(dq,x)+dot(q0,dk[i]));
  const dsBilinear=dk.map(x=>dot(dq,x));
  const ds=dsLinear.map((x,i)=>x+dsBilinear[i]);
  const row=Array.from({length:n},(_,i)=>Array.from({length:d},(_,j)=>W*w[i]*V[j]+alpha[i]*dot(q0,K.map(a=>a[j]))+(i===q?W*W*c[j]+sum(alpha.map((a,k)=>a*dot(k0[k],Q.map(r=>r[j])))):0n)));
  const direct=W*W*dot(c,delta[q])+W*dot(w,dv)+dot(alpha,dsLinear);
  const transported=sum(row.map((r,i)=>dot(r,delta[i])));
  if(transported!==direct)throw Error("transported identity");
  if(transported+dot(alpha,dsBilinear)!==W*W*dot(c,delta[q])+W*dot(w,dv)+dot(alpha,ds))throw Error("bilinear identity");
  transportChecks+=2;
  for(let j=0;j<32;j++){
   // Arbitrary positive masses at an intermediate point; use exact rational moments.
   const p=Array.from({length:n},()=>rng()%29n),Z=sum(p);
   if(Z===0n)continue;
   const v=v0.map((x,i)=>32n*x+BigInt(j)*dv[i]); // values scaled by 32
   const a=dv.map(x=>32n*x);
   const m=x=>dot(p,x);
   const D=m(ds),A=m(a),B=m(v),D2=m(ds.map(x=>x*x));
   const cov=Z*m(a.map((x,i)=>x*ds[i]))-A*D;
   const variance=Z*D2-D*D;
   const T=Z*Z*m(v.map((x,i)=>x*ds[i]*ds[i]))-Z*B*D2-2n*Z*D*m(v.map((x,i)=>x*ds[i]))+2n*B*D*D;
   const expanded=sum(p.map((x,i)=>x*(Z*v[i]-B)*(Z*ds[i]-D)**2n));
   if(T*Z!==expanded)throw Error("third moment expansion");
   const F2=2n*Z*cov+T; // /Z^3
   if(variance<0n||4n*variance>Z*Z*range(ds)**2n)throw Error("variance range");
   if(4n*abs(cov)>Z*Z*range(a)*range(ds))throw Error("covariance range");
   if(abs(T)>Z*range(v)*variance)throw Error("weighted third moment");
   if(4n*abs(F2)>Z**3n*(2n*range(a)*range(ds)+range(v)*range(ds)**2n))throw Error("curvature range");
   momentChecks++;curvatureChecks++;
  }
  // A uniform score shift leaves both centered score terms exactly zero.
  const uniform=Array(n).fill(7n);
  if(dot(alpha,uniform)!==0n||range(uniform)!==0n)throw Error("shift invariance");
  constantChecks++;cases++;
 }
 return {schema:"cert-dyn-16-centered-attention-v1",cases,exact_joint_qkv_transport_identities:transportChecks,exact_probability_moment_checks:momentChecks,exact_curvature_range_checks:curvatureChecks,uniform_score_shift_controls:constantChecks,scope:"exact integer/rational moment and transport identities at constructed points; the continuous softmax Taylor theorem and native interval construction are separate"};
}

console.log(JSON.stringify(run(),null,2));
