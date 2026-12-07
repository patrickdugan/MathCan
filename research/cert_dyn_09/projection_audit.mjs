const S=16n;
function min(a,b){return a<b?a:b}

function max(a,b){return a>b?a:b}

function sum(xs){return xs.reduce((a,b)=>a+b,0n)}

function extremum(l,u,v,upper){
 const order=v.map((_,i)=>i).sort((i,j)=>v[i]===v[j]?i-j:(upper?v[i]>v[j]:v[i]<v[j])?-1:1);
 let rem=S-sum(l),p=l.slice(),cut=v[order[0]];
 if(rem<0n||sum(u)<S||l.some((a,i)=>a<0n||a>u[i]||u[i]>S))throw Error("invalid simplex");
 for(const i of order){const take=min(rem,u[i]-l[i]);p[i]+=take;rem-=take;if(take)cut=v[i]}
 if(rem!==0n||sum(p)!==S)throw Error("allocation");
 const value=sum(p.map((a,i)=>a*v[i]));
 const dual=S*cut+sum(v.map((a,i)=>{const b=(a-cut)*l[i],c=(a-cut)*u[i];return upper?max(b,c):min(b,c)}));
 if(value!==dual)throw Error("duality");
 return value;
}

function project(lo,hi,w){
 return [sum(w.map((a,i)=>min(a*lo[i],a*hi[i]))),sum(w.map((a,i)=>max(a*lo[i],a*hi[i])))];
}

function brute(l,u,lo,hi){
 let low=null,high=null,count=0;
 function rec(i,r,a,b){
  if(i===l.length){if(r!==0n)return;count++;low=low===null?a:min(low,a);high=high===null?b:max(high,b);return}
  for(let k=l[i];k<=min(u[i],r);k++)rec(i+1,r-k,a+k*lo[i],b+k*hi[i]);
 }
 rec(0,S,0n,0n);return {low,high,count};
}

function run(){
 let seed=20261207n;const rnd=()=>seed=(1664525n*seed+1013904223n)%(1n<<32n);
 let cases=0,strict=0,oracleChecks=0,assignments=0,mutants=0,oldWidth=0n,newWidth=0n,exactCancellation=0;
 for(let i=0;i<128;i++){
  const n=3+i%3,d=2+i%3,mass=Array(n).fill(0n);
  for(let j=0;j<16;j++)mass[Number(rnd()%BigInt(n))]++;
  const l=mass.map(x=>max(0n,x-1n-rnd()%4n)),u=mass.map(x=>min(S,x+1n+rnd()%4n));
  const vl=Array.from({length:n},()=>{const a=rnd()%257n-128n;return Array.from({length:d},(_,j)=>j===0?a:j===1?a+(rnd()%9n-4n):rnd()%33n-16n)});
  const vu=vl.map(r=>r.map(x=>x+rnd()%5n));
  const w=Array.from({length:d},(_,j)=>j===0?1n:j===1?-1n:rnd()%3n-1n);
  const cl=Array.from({length:d},(_,j)=>extremum(l,u,vl.map(r=>r[j]),false));
  const cu=Array.from({length:d},(_,j)=>extremum(l,u,vu.map(r=>r[j]),true));
  const [oldLo,oldHi]=project(cl,cu,w);
  const vp=vl.map((r,j)=>project(r,vu[j],w));
  const a=vp.map(x=>x[0]),b=vp.map(x=>x[1]);
  const low=extremum(l,u,a,false),high=extremum(l,u,b,true);
  const oracle=brute(l,u,a,b);
  if(low!==oracle.low||high!==oracle.high)throw Error("oracle mismatch");
  if(low<oldLo||high>oldHi)throw Error("nesting");
  if(high-low<oldHi-oldLo)strict++;
  oldWidth+=oldHi-oldLo;newWidth+=high-low;cases++;oracleChecks+=2;assignments+=oracle.count;
  if(low+1n<=oracle.low||high-1n>=oracle.high)throw Error("inward mutation");mutants+=2;
 }
 // Equal value coordinates and signed projection (1,-1): exact
 // cancellation even when the common attention weight is uncertain.
 for(let i=0;i<16;i++){
  const v=[-20n-BigInt(i),30n+BigInt(i)],l=[0n,0n],u=[S,S];
  const a=extremum(l,u,v,false),b=extremum(l,u,v,true);
  const p=v.map(x=>project([x,x],[x,x],[1n,-1n]));
  if(a-b>=0n||extremum(l,u,p.map(x=>x[0]),false)!==0n||extremum(l,u,p.map(x=>x[1]),true)!==0n)throw Error("cancellation");
  exactCancellation++;
 }
 return {schema:"cert-dyn-09-projection-v1",cases,strict_width_improvements:strict,primal_dual_oracle_extrema:oracleChecks,enumerated_probability_assignments:assignments,inward_mutations_rejected:mutants,exact_cancellation_controls:exactCancellation,aggregate_width_ratio:Number(oldWidth)/Number(newWidth),scope:"constructed integer probability-box and value-box relaxations; fixed signed output coefficients, continuous simplex dual witnesses plus discrete exhaustive oracle"};
}
console.log(JSON.stringify(run(),null,2));
