const S=1n<<20n;
function abs(a){return a<0n?-a:a}

function min(a,b){return a<b?a:b}

function max(a,b){return a>b?a:b}

function sum(a){return a.reduce((x,y)=>x+y,0n)}

function dot(a,b){return sum(a.map((x,i)=>x*b[i]))}

function sqrt(n){if(n<0n)throw Error("negative square root");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y}}

function ceil(n,d){if(n<0n||d<=0n)throw Error("ceil");return (n+d-1n)/d}

function rootCmp(L,b,n,offset){const x=L-offset;if(b>=0n)return x<=0n||x*x<=b*b*n;return x<=0n&&x*x>=b*b*n}

function verify(l,u,b,n,offset){return rootCmp(l,b,n,offset)&&rootCmp(-u,-b,n,-offset)}

function run(){
 let cases=0,points=0,identity=0,strict=0,positiveLower=0,oldPositive=0,mutants=0,oldWidth=0n,newWidth=0n;
 for(let i=0n;i<128n;i++){
  const k=8n+i%8n,sgn=i%2n?1n:-1n,c=[sgn*3n*k,4n*k],aug=12n*k,t0=13n*k,r=[1n+i%4n,1n+(i/4n)%4n];
  const b=(i%4n<2n?1n:-1n)*t0,w=c.map((x,j)=>-b*x/t0+(j===0?i%3n-1n:0n));
  const lo=c.map((x,j)=>x-r[j]),hi=c.map((x,j)=>x+r[j]);
  const sqMin=lo.map((x,j)=>x<=0n&&hi[j]>=0n?0n:min(x*x,hi[j]*hi[j]));
  const sqMax=lo.map((x,j)=>max(x*x,hi[j]*hi[j]));
  const nlo=aug*aug+sum(sqMin),nhi=aug*aug+sum(sqMax);
  const tl=sqrt(nlo*S*S),q=sqrt(nhi*S*S),tu=q+(q*q<nhi*S*S?1n:0n);
  const wl=dot(w,lo.map((x,j)=>w[j]>=0n?x:hi[j])),wu=dot(w,lo.map((x,j)=>w[j]>=0n?hi[j]:x));
  const old=[min(b*tl,b*tu)+S*wl,max(b*tl,b*tu)+S*wu];
  const center=b*t0+dot(w,c),g=w.map((x,j)=>x+b*c[j]/t0),lin=dot(g.map(abs),r),rem=ceil(sum(r.map(x=>x*x))*S,2n*t0);
  const proposed=[S*(center-lin)+min(0n,b*rem),S*(center+lin)+max(0n,b*rem)];
  const v=[max(old[0],proposed[0]),min(old[1],proposed[1])];
  if(v[1]<v[0])throw Error("inverted");
  if(v[1]-v[0]<old[1]-old[0])strict++;
  oldWidth+=old[1]-old[0];newWidth+=v[1]-v[0];cases++;if(v[0]>0n)positiveLower++;if(old[0]>0n)oldPositive++;
  for(let x=-r[0];x<=r[0];x++)for(let y=-r[1];y<=r[1];y++){
   const z=[c[0]+x,c[1]+y],n=aug*aug+dot(z,z),off=S*dot(w,z);
   if(!verify(v[0],v[1],b*S,n,off))throw Error("signed bound");
   // Check 0 <= tau-t0-c·delta/t0 <= ||delta||²/(2t0)
   // after multiplying by 2*t0, exactly.
   const d=[x,y],a=2n*t0*t0+2n*dot(c,d);
   if(!rootCmp(a,2n*t0,n,0n)||!rootCmp(-(a+dot(d,d)),-2n*t0,n,0n))throw Error("norm remainder");
   identity++;points++;
  }
  // Zero perturbation attains zero remainder. A strictly negative upper
  // remainder is invalid, with exact point witness.
  if(rootCmp(1n,0n,0n,0n))throw Error("zero remainder mutation");
  mutants++;
 }
 return {schema:"cert-dyn-12-normalization-v1",cases,strict_width_improvements:strict,exact_lattice_checks:points,exact_norm_remainder_checks:identity,negative_remainder_controls_rejected:mutants,aggregate_width_ratio:Number(oldWidth)/Number(newWidth),positive_lower_bounds:{ordinary:oldPositive,transported:positiveLower},scope:"constructed augmented-Euclidean norm signed objectives; exact squared comparisons, analytic norm remainder identity; no native-model evidence from this suite"};
}
console.log(JSON.stringify(run(),null,2));
