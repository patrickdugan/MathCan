function abs(x){return x<0n?-x:x}

function min(a,b){return a<b?a:b}

function max(a,b){return a>b?a:b}

function sum(xs){return xs.reduce((s,x)=>s+x,0n)}

function dot(a,b){return sum(a.map((x,i)=>x*b[i]))}

function times(a,b){const x=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [x.reduce(min),x.reduce(max)]}

function add(a,b){return [a[0]+b[0],a[1]+b[1]]}

function sq(a){return [a[0]<=0n&&a[1]>=0n?0n:min(a[0]**2n,a[1]**2n),max(a[0]**2n,a[1]**2n)]}

function intersect(a,b){const lo=max(a[0],b[0]),hi=min(a[1],b[1]);if(lo>hi)throw Error("empty intersection");return [lo,hi]}

function bound(G,U,r,g,u,sgn){
 const dg=dot(G.map(abs),r),du=dot(U.map(abs),r);
 const plus=dot(G.map((x,i)=>abs(x+U[i])),r),minus=dot(G.map((x,i)=>abs(x-U[i])),r);
 const f=sgn*g*g,fp=2n*sgn*g,a=fp*u,b=f;
 const L=2n*(abs(a)*dg+abs(b)*du);
 const P=abs(a+b)*plus+abs(a-b)*minus;
 const direct=dot(G.map((x,i)=>abs(a*x+b*U[i])),r)*2n;
 if(direct>min(L,P))throw Error("linear enclosure");
 const rem=2n*(abs(fp)*dg*du+dg*dg*(abs(u)+du));
 const naive=times(times([sgn,sgn],sq([g-dg,g+dg])),[u-du,u+du]).map(x=>2n*x);
 const center=2n*f*u;
 const ordinary=intersect(naive,[center-L-rem,center+L+rem]);
 const polarized=intersect(ordinary,[center-P-rem,center+P+rem]);
 return {L,P,direct,rem,ordinary,polarized,center,a,b};
}

function run(){
 let state=20261207n;const rng=()=>state=(1664525n*state+1013904223n)%(1n<<32n);
 let cases=0,linearImproved=0,productImproved=0,lattice=0,identity=0,mutants=0,controls=0,old=0n,neu=0n;
 for(let k=0;k<128;k++){
  const n=2+k%4,r=Array.from({length:n},()=>1n+rng()%3n),G=r.map(()=>rng()%13n-6n);
  const U=k%2===0?G.map(x=>x+rng()%3n-1n):r.map(()=>rng()%13n-6n);
  const g=32n+2n*(rng()%17n),u=k%2===0?-g/2n+(rng()%3n-1n):rng()%65n-32n,sgn=k%3===0?-1n:1n;
  const z=bound(G,U,r,g,u,sgn);
  if(z.P<z.L)linearImproved++;
  if(z.polarized[1]-z.polarized[0]<z.ordinary[1]-z.ordinary[0])productImproved++;
  old+=z.ordinary[1]-z.ordinary[0];neu+=z.polarized[1]-z.polarized[0];cases++;
  function check(i,x){
   if(i<n){for(const v of [-r[i],0n,r[i]])check(i+1,x.concat(v));return}
   const dg=dot(G,x),du=dot(U,x),linear=2n*(z.a*dg+z.b*du);
   const p=(z.a+z.b)*(dg+du)+(z.a-z.b)*(dg-du);
   if(p!==linear)throw Error("polarization");
   const actual=2n*sgn*(g+dg)**2n*(u+du);
   if(abs(actual-z.center-linear)>z.rem||actual<z.polarized[0]||actual>z.polarized[1])throw Error("enclosure");
   identity++;lattice++;
  }check(0,[]);
 }
 for(let i=1n;i<=16n;i++){
  const G=[i,2n],U=G.slice(),r=[2n,3n],g=40n,u=-20n;
  const z=bound(G,U,r,g,u,1n);
  if(z.P!==0n||z.L<=0n||z.direct!==0n)throw Error("cancellation");
  // Exact linear functional is identically zero. Both endpoints attained.
  const witness=r.map((v,j)=>j===0?v:-v);
  const attained=2n*(z.a*dot(G,witness)+z.b*dot(U,witness));
  if(attained!==0n||attained>=1n||attained<=-1n)throw Error("inward mutation witness");
  controls++;mutants+=2;
 }
 return {schema:"cert-dyn-20-polarized-v1",cases,linear_width_improved:linearImproved,product_width_improved:productImproved,exact_lattice_enclosure_checks:lattice,exact_polarization_identities:identity,exact_linear_cancellation_controls:controls,inward_zero_linear_mutations_rejected:mutants,aggregate_product_width_ratio:Number(old)/Number(neu),scope:"constructed signed quadratic-gate affine-deviation fixtures; exact polynomial remainder; native SiLU analytic bound and implementation checked separately"}
}

console.log(JSON.stringify(run(),null,2));
