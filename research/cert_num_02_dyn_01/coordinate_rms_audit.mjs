const S=1n<<30n;
function isqrt(n){if(n<0n)throw Error("negative");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}

function ceilSqrtRatio(a,b){let q=isqrt(a/b);return q+(q*q*b<a?1n:0n)}

function abs(x){return x<0n?-x:x}

function min(a,b){return a<b?a:b}

function max(a,b){return a>b?a:b}

function floor(n,d){return n>=0n?n/d:-((-n+d-1n)/d)}

function ceil(n,d){return -floor(-n,d)}

function coord(lo,hi){
 const d=BigInt(lo.length),l=lo.map((x,i)=>x<=0n&&hi[i]>=0n?0n:min(x*x,hi[i]*hi[i])),u=lo.map((x,i)=>max(x*x,hi[i]*hi[i]));
 const L=l.reduce((a,b)=>a+b,0n),U=u.reduce((a,b)=>a+b,0n);
 const numerator=d*S**4n*100000n;
 const fl=isqrt(numerator/(100000n*U+d*S*S)),fu=ceilSqrtRatio(numerator,100000n*L+d*S*S);
 const base=lo.map((x,i)=>{const p=[x*fl,x*fu,hi[i]*fl,hi[i]*fu];return [floor(p.reduce(min),S),ceil(p.reduce(max),S)]});
 const endpoint=(x,other,upper)=>{
  const n=d*x*x*S*S*100000n,den=100000n*(x*x+other)+d*S*S;
  if(x>=0n)return upper?ceilSqrtRatio(n,den):isqrt(n/den);
  return upper?-isqrt(n/den):-ceilSqrtRatio(n,den);
 };
 const tight=lo.map((x,i)=>[endpoint(x,x<0n?L-l[i]:U-u[i],false),endpoint(hi[i],hi[i]>0n?L-l[i]:U-u[i],true)]);
 return {base,tight};
}

function run(){
 let state=20261207n;const rng=()=>state=(1664525n*state+1013904223n)%(1n<<32n);
 let boxes=0,coordinates=0,strict=0,checks=0,baseWidth=0n,tightWidth=0n,invalid=0;
 for(let i=0;i<128;i++){
  const d=2+i%7,lo=Array.from({length:d},()=> (rng()%257n-128n)*S/64n),hi=lo.map(x=>x+(1n+rng()%65n)*S/64n);
  if(i%8===0){lo[0]=0n;hi[0]=0n}
  const {base,tight}=coord(lo,hi);
  for(let j=0;j<d;j++){
   const [a,b]=base[j],[c,e]=tight[j];
   if(c<a||e>b||c>e)throw Error("not nested");
   if(e-c<b-a)strict++;
   baseWidth+=b-a;tightWidth+=e-c;coordinates++;
   // Independent exact extremizer of other squared coordinates for both endpoints.
   for(const upper of [false,true]){
    const x=upper?hi[j]:lo[j],p=lo.map((v,k)=>{if(k===j)return x;const w=hi[k];const wantMin=upper?x>0n:x<0n;return wantMin?(v<=0n&&w>=0n?0n:abs(v)<abs(w)?v:w):abs(v)>abs(w)?v:w});
    const N=BigInt(d)*x*x*S*S*100000n,D=100000n*p.reduce((a,b)=>a+b*b,0n)+BigInt(d)*S*S;
    const q=upper?e:c;
    const correct=x>=0n?(upper?q>=0n&&q*q*D>=N:q<=0n||q*q*D<=N):(upper?q>=0n||q*q*D<=N:q<=0n&&q*q*D>=N);
    if(!correct)throw Error("endpoint witness");
    const m=upper?q-1n:q+1n;
    const mutant=x>=0n?(upper?m>=0n&&m*m*D>=N:m<=0n||m*m*D<=N):(upper?m>=0n||m*m*D<=N:m<=0n&&m*m*D>=N);
    if(mutant)throw Error("non-tight grid endpoint");
    invalid++;checks++;
   }
  }
  boxes++;
 }
 return {schema:"cert-dyn-07-rms-v1",boxes,coordinates,strict_improvements:strict,exact_extremizer_checks:checks,one_grid_unit_inward_mutations_rejected:invalid,aggregate_width_ratio:Number(baseWidth)/Number(tightWidth),scope:"exact BigInt audit of coordinatewise RMSNorm extrema on synthetic boxes; ideal real arithmetic"};
}
console.log(JSON.stringify(run(),null,2));
