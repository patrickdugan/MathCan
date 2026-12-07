function mn(a,b){return a<b?a:b}

function mx(a,b){return a>b?a:b}

function floor(n,d){return n>=0n?n/d:-((-n+d-1n)/d)}

function ceil(n,d){return -floor(-n,d)}

function sum(a){return a.reduce((s,x)=>s+x,0n)}

function ratio(lo,hi,v,upper){
 if(!lo.length||lo.some((x,i)=>x<0n||x>hi[i])||sum(hi)<=0n)throw Error("invalid weight box");
 const order=v.map((_,i)=>i).sort((i,j)=>v[i]===v[j]?i-j:(upper?v[i]>v[j]:v[i]<v[j])?-1:1);
 let d=sum(lo),n=sum(lo.map((x,i)=>x*v[i])),best=null;
 function candidate(){if(d>0n&&(best===null||(upper?n*best[1]>best[0]*d:n*best[1]<best[0]*d)))best=[n,d]}
 candidate();for(const i of order){const a=hi[i]-lo[i];d+=a;n+=a*v[i];candidate()}
 if(best===null)throw Error("no candidate");
 const t=upper?ceil(best[0],best[1]):floor(best[0],best[1]);
 const dual=sum(v.map((x,i)=>{const a=lo[i]*(x-t),b=hi[i]*(x-t);return upper?mx(a,b):mn(a,b)}));
 if(upper?dual>0n:dual<0n)throw Error("invalid ratio dual");
 return {t,best};
}

function brute(lo,hi,v,upper){
 let best=null,count=0;
 for(let m=0;m<2**lo.length;m++){
  const w=lo.map((x,i)=>m>>i&1?hi[i]:x),d=sum(w),n=sum(w.map((x,i)=>x*v[i]));
  if(d===0n)continue;
  count++;if(best===null||(upper?n*best[1]>best[0]*d:n*best[1]<best[0]*d))best=[n,d];
 }
 return {best,count};
}

function simplex(l,u,v,S,upper){
 let rem=S-sum(l),n=sum(v.map((x,i)=>x*l[i]));
 const order=v.map((_,i)=>i).sort((i,j)=>v[i]===v[j]?i-j:(upper?v[i]>v[j]:v[i]<v[j])?-1:1);
 if(rem<0n||sum(u)<S)throw Error("infeasible simplex");
 for(const i of order){const a=mn(rem,u[i]-l[i]);n+=a*v[i];rem-=a}
 if(rem)throw Error("unfilled simplex");
 return upper?ceil(n,S):floor(n,S);
}

function run(){
 let state=20261207n;const rng=()=>state=(1664525n*state+1013904223n)%(1n<<32n);
 let cases=0,extrema=0,vertices=0,strict=0,oldWidth=0n,newWidth=0n,mutants=0,zeroLower=0;
 const S=1048576n;
 for(let k=0;k<128;k++){
  const d=3+k%5;
  const lo=Array.from({length:d},()=>k%9===0?0n:rng()%97n+1n),hi=lo.map(x=>x+1n+rng()%83n);
  if(sum(lo)===0n)zeroLower++;
  const v=lo.map(()=>rng()%2049n-1024n),w=v.map(x=>x+rng()%65n);
  const a=ratio(lo,hi,v,false),b=ratio(lo,hi,w,true),al=brute(lo,hi,v,false),bu=brute(lo,hi,w,true);
  if(a.best[0]*al.best[1]!==al.best[0]*a.best[1]||b.best[0]*bu.best[1]!==bu.best[0]*b.best[1])throw Error("corner oracle");
  if((a.t+1n)*al.best[1]<=al.best[0]||(b.t-1n)*bu.best[1]>=bu.best[0])throw Error("inward mutation");
  const pl=lo.map((x,i)=>floor(x*S,x+sum(hi)-hi[i])),pu=hi.map((x,i)=>ceil(x*S,x+sum(lo)-lo[i]));
  const old=[simplex(pl,pu,v,S,false),simplex(pl,pu,w,S,true)];
  if(a.t<old[0]||b.t>old[1])throw Error("not nested");
  if(b.t-a.t<old[1]-old[0])strict++;
  oldWidth+=old[1]-old[0];newWidth+=b.t-a.t;cases++;extrema+=2;vertices+=al.count+bu.count;mutants+=2;
 }
 for(const upper of [false,true]){const a=ratio([0n,1n],[9n,8n],[7n,7n],upper);if(a.t!==7n)throw Error("constant control")}
 return {schema:"cert-dyn-15-ratio-v1",cases,exact_fractional_extrema:extrema,independent_vertex_evaluations:vertices,strict_width_improvements:strict,zero_lower_mass_cases:zeroLower,inward_grid_mutations_rejected:mutants,constant_value_controls:2,aggregate_width_ratio:Number(oldWidth)/Number(newWidth),scope:"exact rational weighted-average extrema on independent nonnegative weight boxes with positive denominator; box relaxation of softmax scores and values"};
}

console.log(JSON.stringify(run(),null,2));
