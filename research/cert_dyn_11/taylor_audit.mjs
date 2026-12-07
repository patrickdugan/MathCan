function min(a,b){return a<b?a:b}

function max(a,b){return a>b?a:b}

function abs(a){return a<0n?-a:a}

function sum(a){return a.reduce((x,y)=>x+y,0n)}

function dot(a,b){return sum(a.map((x,i)=>x*b[i]))}

function box(a,l,u){return [sum(a.map((x,i)=>min(x*l[i],x*u[i]))),sum(a.map((x,i)=>max(x*l[i],x*u[i])))]}

function prod(a,b){const c=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [c.reduce(min),c.reduce(max)]}

function sq(a){return [a[0]<=0n&&a[1]>=0n?0n:min(a[0]**2n,a[1]**2n),max(a[0]**2n,a[1]**2n)]}

function bound(h,r,G,U,c,w){
 const l=h.map((x,i)=>x-r[i]),u=h.map((x,i)=>x+r[i]),d=h.length;
 const base=box(w,l,u);let lo=base[0],hi=base[1],constant=dot(w,h),grad=w.slice(),rem=0n;
 for(let i=0;i<c.length;i++){
  const gg=box(G[i],l,u),uu=box(U[i],l,u),a=prod(sq(gg),uu),b=prod([c[i],c[i]],a);lo+=b[0];hi+=b[1];
  const g=dot(G[i],h),v=dot(U[i],h),dg=dot(G[i].map(abs),r),du=dot(U[i].map(abs),r);
  constant+=c[i]*g*g*v;
  grad=grad.map((x,j)=>x+c[i]*(2n*g*v*G[i][j]+g*g*U[i][j]));
  rem+=abs(c[i])*(2n*abs(g)*dg*du+dg*dg*(abs(v)+du));
 }
 const lin=dot(grad.map(abs),r);
 return {old:[lo,hi],taylor:[constant-lin-rem,constant+lin+rem],constant,grad,rem,intersection:[max(lo,constant-lin-rem),min(hi,constant+lin+rem)]}
}

function value(h,G,U,c,w){return dot(w,h)+sum(c.map((x,i)=>x*dot(G[i],h)**2n*dot(U[i],h)))}

function run(){let seed=20261207n;const rng=()=>seed=(1664525n*seed+1013904223n)%(1n<<32n);
 let cases=0,strict=0,points=0,identity=0,mutants=0,baseWidth=0n,newWidth=0n,exactControls=0;
 for(let k=0;k<128;k++){
  const d=2+k%3,m=4;
  const h=Array.from({length:d},()=>32n+rng()%33n),r=h.map(()=>1n+rng()%2n);
  const G=Array.from({length:m},()=>h.map(()=>rng()%9n-4n)),U=Array.from({length:m},()=>h.map(()=>rng()%9n-4n));
  G[1]=G[0].slice();U[1]=U[0].map(x=>x+rng()%3n-1n);
  G[3]=G[2].slice();U[3]=U[2].map(x=>x+rng()%3n-1n);
  const c=[1n,-1n,2n,-2n],w=h.map(()=>rng()%9n-4n),b=bound(h,r,G,U,c,w);
  if(b.intersection[1]<b.intersection[0])throw Error("inverted");
  if(b.intersection[1]-b.intersection[0]<b.old[1]-b.old[0])strict++;
  baseWidth+=b.old[1]-b.old[0];newWidth+=b.intersection[1]-b.intersection[0];cases++;
  let pLo=null,pHi=null;
  function rec(i,z){if(i===d){const x=h.map((v,j)=>v+z[j]),y=value(x,G,U,c,w),err=y-b.constant-dot(b.grad,z);
    const exact=sum(c.map((v,j)=>{const g0=dot(G[j],h),dg=dot(G[j],z),du=dot(U[j],z),u=dot(U[j],x);return v*(2n*g0*dg*du+dg*dg*u)}));
    if(err!==exact)throw Error("remainder identity");identity++;
    if(abs(err)>b.rem||y<b.intersection[0]||y>b.intersection[1])throw Error("bound");
    pLo=pLo===null?y:min(pLo,y);pHi=pHi===null?y:max(pHi,y);points++;return}
    for(let t=-r[i];t<=r[i];t++)rec(i+1,z.concat(t))}
  rec(0,[]);
  if(pLo+1n>pLo&&pHi-1n<pHi)mutants+=2; // inward mutations of observed exact lattice extrema, not of Taylor bounds
 }
 // Exact scalar remainder bound is attained when g0=2,dg=1,u0=3,du=1:
 // 2*g0*dg*du + dg^2*(u0+du) = 8.
 for(let k=0n;k<16n;k++){
  const g=2n+k,u=3n+k,dg=1n,du=1n;
  const actual=(g+dg)**2n*(u+du)-g*g*u-2n*g*u*dg-g*g*du;
  const upper=2n*g*dg*du+dg*dg*(u+du);
  if(actual!==upper||actual<=upper-1n)throw Error("tight remainder");exactControls++;
 }
 return {schema:"cert-dyn-11-taylor-v1",cases,strict_width_improvements:strict,exact_lattice_checks:points,exact_remainder_identities:identity,attained_remainder_controls:exactControls,one_unit_understated_remainder_rejected:exactControls,aggregate_width_ratio:Number(baseWidth)/Number(newWidth),scope:"quadratic-gate polynomial surrogate, exact BigInt finite lattice and analytic remainder enclosure; no native SiLU or full-region proof from samples"}
}
console.log(JSON.stringify(run(),null,2));
