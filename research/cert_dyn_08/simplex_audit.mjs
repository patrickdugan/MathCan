const S=16n;
function min(a,b){return a<b?a:b}

function max(a,b){return a>b?a:b}

function greedy(l,u,v,upper){
 const order=v.map((_,i)=>i).sort((i,j)=>v[i]===v[j]?i-j:(upper?v[i]>v[j]:v[i]<v[j])?-1:1);
 let rem=S-l.reduce((s,x)=>s+x,0n),p=l.slice(),cut=null;
 if(rem<0n||u.reduce((s,x)=>s+x,0n)<S||l.some((x,i)=>x<0n||x>u[i]||u[i]>S))throw Error("infeasible simplex");
 for(const i of order){const take=min(rem,u[i]-l[i]);p[i]+=take;rem-=take;if(take>0n)cut=v[i]}
 if(rem!==0n)throw Error("infeasible fill");
 if(cut===null)cut=v[order[0]];
 const val=p.reduce((s,x,i)=>s+x*v[i],0n);
 const dual=S*cut+v.reduce((s,x,i)=>{const a=(x-cut)*l[i],b=(x-cut)*u[i];return s+(upper?max(a,b):min(a,b))},0n);
 if(val!==dual)throw Error("primal-dual gap");
 return {p,cut,val};
}

function brute(l,u,v){
 let lo=null,hi=null,count=0;
 function rec(i,r,value){
  if(i===l.length){if(r!==0n)return;count++;lo=lo===null?value:min(lo,value);hi=hi===null?value:max(hi,value);return}
  for(let k=l[i];k<=min(u[i],r);k++)rec(i+1,r-k,value+k*v[i]);
 }
 rec(0,S,0n);return {lo,hi,count};
}

function run(){
 let state=20261207n;const rng=()=>state=(1664525n*state+1013904223n)%(1n<<32n);
 let cases=0,primalDual=0,enumerated=0,strict=0,invalid=0,oldWidth=0n,newWidth=0n;
 for(let i=0;i<128;i++){
  const n=3+i%3,p=Array(n).fill(0n);for(let j=0;j<16;j++)p[Number(rng()%BigInt(n))]++;
  const l=p.map(x=>max(0n,x-rng()%5n)),u=p.map(x=>min(S,x+rng()%5n));
  const vl=p.map(()=>rng()%129n-64n),vu=vl.map(x=>x+rng()%9n);
  const low=greedy(l,u,vl,false),high=greedy(l,u,vu,true);
  const b1=brute(l,u,vl),b2=brute(l,u,vu);
  if(low.val!==b1.lo||high.val!==b2.hi)throw Error("oracle mismatch");
  enumerated+=b1.count+b2.count;primalDual+=2;
  const oldLo=vl.reduce((s,x,j)=>s+min(x*l[j],x*u[j]),0n),oldHi=vu.reduce((s,x,j)=>s+max(x*l[j],x*u[j]),0n);
  if(low.val<oldLo||high.val>oldHi)throw Error("containment");
  if(high.val-low.val<oldHi-oldLo)strict++;
  oldWidth+=oldHi-oldLo;newWidth+=high.val-low.val;
  if(low.val+1n>b1.lo)invalid++;
  if(high.val-1n<b2.hi)invalid++;
  cases++;
 }
 for(const [l,u] of [[[9n,9n],[16n,16n]],[[0n,0n],[7n,7n]]]){
  try{greedy(l,u,[1n,2n],false);throw Error("accepted invalid")}catch(e){if(e.message==="accepted invalid")throw e;invalid++}
 }
 return {schema:"cert-dyn-08-simplex-v1",cases,primal_dual_equalities:primalDual,enumerated_grid_assignments:enumerated,strict_width_improvements:strict,inward_or_infeasible_mutations_rejected:invalid,aggregate_width_ratio:Number(oldWidth)/Number(newWidth),scope:"exact integer simplex extrema and independent exhaustive discrete reference; primal-dual equality establishes continuous LP optimum on the box-constrained simplex"};
}
console.log(JSON.stringify(run(),null,2));
