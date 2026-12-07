function sum(a){return a.reduce((s,x)=>s+x,0n)}

function abs(a){return a<0n?-a:a}

function dot(a,b){return sum(a.map((x,i)=>x*b[i]))}

function isqrt(n){if(n<0n)throw Error("sqrt");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}

function csqrt(n){let s=isqrt(n);return s+(s*s<n?1n:0n)}

function ceil(n,d){if(n<0n||d<=0n)throw Error("ceil");return (n+d-1n)/d}

function max(a){return a.reduce((a,b)=>a>b?a:b)}

function mv(A,v){return A.map(a=>dot(a,v))}

function trans(A){return A[0].map((_,j)=>A.map(a=>a[j]))}

function gram(A){const C=trans(A);return C.map(a=>C.map(b=>dot(a,b)))}

function weightedUpper(hi,x,P){if(hi.some(a=>a<0n||a>P)||sum(hi)<P||x.some(a=>a<0n))throw Error("invalid mass");return [max(x),ceil(dot(hi,x),P)].reduce((a,b)=>a<b?a:b)}

function run(){
 let seed=20261208n;const rng=()=>seed=(6364136223846793005n*seed+1442695040888963407n)&((1n<<64n)-1n);const s=()=>rng()%23n-11n;
 let grams=0,gramCorners=0,rms=0,cov=0,weighted=0,rounding=0;
 for(let t=0;t<128;t++){
  const d=2+t%4,m=2+t%3,n=3+t%5;
  const A=Array.from({length:m},()=>Array.from({length:d},s)),G=gram(A);
  const B=max(G.map(a=>sum(a.map(abs))));
  const N=csqrt(B);
  if(N*N<B||(N>0n&&(N-1n)**2n>=B))throw Error("gram sqrt");
  for(let mask=0;mask<2**d;mask++){const x=Array.from({length:d},(_,j)=>(mask>>j&1?1n:-1n)*(1n+rng()%7n));const y=mv(A,x);if(dot(y,y)>B*dot(x,x)||dot(y,y)>N*N*dot(x,x))throw Error("Gram upper");gramCorners++}
  grams++;
  const h=Array.from({length:d},s),w=h.map(s),den=dot(h,h)+1n,c=dot(h,w);
  const out=w.map((a,i)=>den*a-h[i]*c);
  if(dot(out,out)>den*den*dot(w,w))throw Error("RMS contraction");rms++;
  const p=Array.from({length:n},()=>1n+rng()%11n),P=sum(p),hi=p.map(x=>x+rng()%(P-x+1n));
  const V=Array.from({length:n},()=>Array.from({length:d},s)),q=p.map(s),means=Array.from({length:d},(_,i)=>sum(p.map((a,j)=>a*V[j][i])));
  const variance=P*sum(V.map((a,i)=>p[i]*dot(a,a)))-dot(means,means);
  const qs=sum(p.map((a,i)=>a*q[i]*q[i]));
  const centered=Array.from({length:d},(_,j)=>sum(p.map((a,i)=>a*(P*V[i][j]-means[j])*q[i])));
  // centered / P²; E||V-EV||²=variance/P²; E(q²)=qs/P.
  if(variance<0n||dot(centered,centered)>P*variance*qs)throw Error("covariance Cauchy");cov++;
  const costs=V.map(a=>dot(a,a)),upper=weightedUpper(hi,costs,P);
  if(upper*P<dot(p,costs))throw Error("probability upper");weighted++;
  const S=1n<<48n,a=1n+rng()%S,b=1n+rng()%S,z=ceil(a*b,S);
  if(z*S<a*b||(z-1n)*S>=a*b)throw Error("upward rounding");rounding++;
 }
 return {schema:"cert-dyn-25-norm-audit-v1",fixtures:128,gram_bounds:grams,gram_corner_checks:gramCorners,rms_contraction_checks:rms,centered_covariance_checks:cov,probability_weighted_upper_checks:weighted,directed_product_checks:rounding,scope:"exact integer/rational Gram, contraction and covariance fixtures; continuous derivative and full implementation premises remain explicit"};
}

console.log(JSON.stringify(run(),null,2));
