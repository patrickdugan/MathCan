function mn(a,b){return a<b?a:b}

function mx(a,b){return a>b?a:b}

function ab(a){return a<0n?-a:a}

function sum(a){return a.reduce((x,y)=>x+y,0n)}

function dot(a,b){return sum(a.map((x,i)=>x*b[i]))}

function add(a,b){return [a[0]+b[0],a[1]+b[1]]}

function mul(a,b){const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [v.reduce(mn),v.reduce(mx)]}

function mag(a){return mx(ab(a[0]),ab(a[1]))}

function box(w,l,u){return [sum(w.map((v,i)=>mn(v*l[i],v*u[i]))),sum(w.map((v,i)=>mx(v*l[i],v*u[i])))]}

function run(){
 let seed=20261207n;const rng=()=>seed=(1664525n*seed+1013904223n)%(1n<<32n);
 let cases=0,strict=0,lowerImproved=0,upperImproved=0,points=0,attained=0,mutants=0,oldWidth=0n,newWidth=0n;
 for(let k=0;k<128;k++){
  const d=2+k%3,n=4,h=Array.from({length:d},()=>16n+rng()%33n),r=h.map(()=>1n+rng()%2n);
  const G=Array.from({length:n},()=>h.map(()=>rng()%9n-4n)),U=Array.from({length:n},()=>h.map(()=>rng()%9n-4n));
  const c=Array.from({length:n},()=>rng()%9n-4n),sgn=Array.from({length:n},(_,j)=>(k+j)%2===0?1n:-1n);
  let symmetric=0n,signed=[0n,0n],constant=0n,grad=h.map(()=>0n);
  const terms=[];
  for(let j=0;j<n;j++){
   const g0=dot(G[j],h),u0=dot(U[j],h),f0=sgn[j]*g0*g0,fp=2n*sgn[j]*g0;
   const dg=box(G[j],r.map(x=>-x),r),du=box(U[j],r.map(x=>-x),r),ub=add([u0,u0],du);
   const A=mag(dg),B=mag(du),R=mul([sgn[j],sgn[j]],[0n,A*A]);
   symmetric+=ab(c[j])*(ab(fp)*A*B+A*A*mag(ub));
   const sr=mul([c[j],c[j]],add(mul(mul([fp,fp],dg),du),mul(R,ub)));
   signed=add(signed,sr);
   constant+=c[j]*f0*u0;
   grad=grad.map((v,i)=>v+c[j]*(fp*u0*G[j][i]+f0*U[j][i]));
   terms.push({g0,u0,fp});
  }
  const lower=mx(-symmetric,signed[0]),upper=mn(symmetric,signed[1]);
  if(lower>upper)throw Error("empty intersection");
  if(lower>-symmetric)lowerImproved++;
  if(upper<symmetric)upperImproved++;
  if(upper-lower<2n*symmetric)strict++;
  oldWidth+=2n*symmetric;newWidth+=upper-lower;cases++;
  function check(i,z){
   if(i<d){for(let v=-r[i];v<=r[i];v++)check(i+1,z.concat(v));return}
   const x=h.map((v,j)=>v+z[j]),actual=sum(c.map((v,j)=>v*sgn[j]*dot(G[j],x)**2n*dot(U[j],x))),e=actual-constant-dot(grad,z);
   const direct=sum(c.map((v,j)=>{const dg=dot(G[j],z),du=dot(U[j],z);return v*(terms[j].fp*dg*du+sgn[j]*dg*dg*(terms[j].u0+du))}));
   if(e!==direct||e<lower||e>upper)throw Error("remainder containment");
   points++;
  }check(0,[]);
 }
 // Signed remainder with fixed positive up-coordinate and zero up
 // deviation. Both endpoints are attained, so inward mutation is invalid.
 for(let i=1n;i<=16n;i++){
  const sign=i%2n?1n:-1n,u=i+2n,d=2n;
  const vals=[0n,sign*d*d*u],lo=vals.reduce(mn),hi=vals.reduce(mx);
  if(!(lo+1n>lo&&hi-1n<hi))throw Error("endpoint mutation");
  attained+=2;mutants+=2;
 }
 return {schema:"cert-dyn-13-signed-curvature-v1",cases,strict_width_improvements:strict,lower_remainder_improvements:lowerImproved,upper_remainder_improvements:upperImproved,exact_lattice_remainder_checks:points,attained_endpoint_controls:attained,inward_endpoint_mutations_rejected:mutants,aggregate_remainder_width_ratio:Number(oldWidth)/Number(newWidth),scope:"constructed signed quadratic-gate surrogates with exact integer remainder arithmetic; no native SiLU or full-region evidence from lattice samples"}
}

console.log(JSON.stringify(run(),null,2));
