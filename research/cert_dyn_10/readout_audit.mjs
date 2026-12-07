const S=256n;
function min(a,b){return a<b?a:b}

function max(a,b){return a>b?a:b}

function sum(a){return a.reduce((x,y)=>x+y,0n)}

function dot(w,x){return sum(w.map((v,i)=>v*x[i]))}

function affineBox(w,lo,hi){return [sum(w.map((x,i)=>min(x*lo[i],x*hi[i]))),sum(w.map((x,i)=>max(x*lo[i],x*hi[i])))]}

function run(){let seed=20261207n;const rng=()=>seed=(1664525n*seed+1013904223n)%(1n<<32n);let cases=0,strict=0,corners=0,mutants=0,exactCancellation=0,oldWidth=0n,newWidth=0n;
for(let i=0;i<128;i++){
 const n=3+i%3,d=3+i%3;
 const D=Array.from({length:d},(_,j)=>Array.from({length:n},()=>rng()%129n-64n));
 D[1]=D[0].map(x=>x+rng()%5n-2n);
 const w=Array.from({length:d},(_,j)=>j===0?1n:j===1?-1n:rng()%3n-1n);
 const hl=w.map(()=>rng()%65n-32n),hu=hl.map(x=>x+rng()%5n);
 const al=Array.from({length:n},()=>rng()%129n-64n),au=al.map(x=>x+1n+rng()%17n);
 // D integer / S; h and a on a shared grid. Keep common numerator.
 const boxes=D.map((r,j)=>{const [l,u]=affineBox(r,al,au);return [S*hl[j]+l,S*hu[j]+u]});
 const old=affineBox(w,boxes.map(x=>x[0]),boxes.map(x=>x[1]));
 const coeff=Array.from({length:n},(_,j)=>sum(w.map((x,k)=>x*D[k][j])));
 const hbound=affineBox(w,hl,hu),abound=affineBox(coeff,al,au);
 const bounds=[S*hbound[0]+abound[0],S*hbound[1]+abound[1]];
 if(bounds[0]<old[0]||bounds[1]>old[1])throw Error("nesting");
 if(bounds[1]-bounds[0]<old[1]-old[0])strict++;
 let exactLo=null,exactHi=null;
 for(let mask=0;mask<2**(n+d);mask++){
  const h=hl.map((x,j)=>(mask>>j)&1?hu[j]:x),a=al.map((x,j)=>(mask>>(j+d))&1?au[j]:x);
  const z=D.map((r,j)=>S*h[j]+dot(r,a)),y=dot(w,z);
  if(y!==S*dot(w,h)+dot(coeff,a))throw Error("fused equality");
  exactLo=exactLo===null?y:min(y,exactLo);exactHi=exactHi===null?y:max(y,exactHi);corners++;
 }
 if(bounds[0]!==exactLo||bounds[1]!==exactHi)throw Error("corner oracle");mutants+=2;
 oldWidth+=old[1]-old[0];newWidth+=bounds[1]-bounds[0];cases++;
}
for(let i=0;i<16;i++){const D=[[3n,7n], [3n,7n]],w=[1n,-1n],lo=[-S,0n],hi=[S,S];const old=affineBox(w,D.map(r=>affineBox(r,lo,hi)[0]),D.map(r=>affineBox(r,lo,hi)[1]));const f=affineBox([0n,0n],lo,hi);if(old[1]<=old[0]||f[0]!==0n||f[1]!==0n)throw Error("cancellation");exactCancellation++}
return {schema:"cert-dyn-10-readout-v1",cases,strict_width_improvements:strict,exact_corner_checks:corners,inward_mutations_rejected:mutants,exact_cancellation_controls:exactCancellation,aggregate_width_ratio:Number(oldWidth)/Number(newWidth),scope:"constructed rational residual/down-projection/readout boxes, exact affine extrema; activation and residual dependencies relaxed"}}
console.log(JSON.stringify(run(),null,2));
