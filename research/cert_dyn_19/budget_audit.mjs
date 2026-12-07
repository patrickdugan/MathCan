function min(a,b){return a<b?a:b}

function floor(n,d){return n>=0n?n/d:-((-n+d-1n)/d)}

function order(lower,exclude,budget,T,O){
 const neg=[];
 for(let t=0;t<T;t++)for(let j=0;j<O;j++){const i=t*O+j;if(lower[i]<=0n&&!exclude.has(i))neg.push(i)}
 neg.sort((i,j)=>lower[i]<lower[j]?-1:lower[i]>lower[j]?1:i-j);
 const first=[],rest=[],seen=new Set();
 for(const i of neg){const t=Math.floor(i/O);if(seen.has(t))rest.push(i);else{first.push(i);seen.add(t)}}
 return first.concat(rest).slice(0,budget)
}

function apply(lower,used,id,delta,sigma,S){
 if(!Number.isInteger(id)||id<0||id>=lower.length||used.has(id)||delta<0n||sigma<=0n||S<=0n)throw Error("increment contract");
 const updated=lower.slice();updated[id]+=floor(delta*sigma,S);
 const next=new Set(used);next.add(id);
 return [updated,next]
}

function run(){
 const S=256n,T=8,O=8,N=T*O;
 let state=20261207n;const rng=()=>state=(1664525n*state+1013904223n)%(1n<<32n);
 let cases=0,objectiveChecks=0,selected=0,recovered=0,mutants=0,positivePreserved=0,skips=0;
 for(let k=0;k<128;k++){
  const rows=Array.from({length:N},()=>{const c=rng()%2000n-1000n,l=rng()%800n-400n,e=rng()%200n-200n,delta=rng()%800n,sl=1n+rng()%512n,s=sl+rng()%64n,lin=rng()%400n,slack=rng()%100n;return {base:c+l+e,delta,sl,s,lin,slack}});
  const old=rows.map(x=>x.base),centered=rows.map(x=>x.base+x.lin);
  const first=order(old,new Set(),1,T,O);
  let lower=centered.slice(),used=new Set();
  for(const i of first){[lower,used]=apply(lower,used,i,rows[i].delta,rows[i].sl,S)}
  const pre=lower.slice(),targets=order(lower,used,6,T,O);
  if(targets.length===0)skips++;
  for(const i of targets){const x=rows[i];[lower,used]=apply(lower,used,i,x.delta,x.sl,S);selected++;if(pre[i]<=0n&&lower[i]>0n)recovered++}
  if(used.size!==first.length+targets.length||targets.length>6)throw Error("budget or duplicate");
  for(let i=0;i<N;i++){
   const x=rows[i];
   // The actual scaled surrogate is at least the old base, true
   // linear increment, and the actual positive-scale offset increment.
   const truth=(x.base+x.lin+x.slack)*S+x.delta*x.s;
   if(lower[i]*S>truth||lower[i]<pre[i])throw Error("unsound combined increment");
   if(pre[i]>0n){if(lower[i]<=0n)throw Error("lost prior sign");positivePreserved++}
   objectiveChecks++;
  }
  if(used.size){const id=used.values().next().value;for(const [j,d,s] of [[id,1n,S],[-1,1n,S],[N,1n,S],[(id+1)%N,-1n,S],[(id+1)%N,1n,0n]]){try{apply(lower,used,j,d,s,S);throw Error("mutation accepted")}catch(e){if(e.message==="mutation accepted")throw e;mutants++}}}
  cases++;
 }
 // Tight negative signed-grid control: adding an offset improvement
 // with a noninteger scaled increment must round down, never up.
 const [a]=apply([-1n],new Set(),0,1n,129n,256n);
 if(a[0]!==-1n)throw Error("rounding control");
 return {schema:"cert-dyn-19-budget-v1",cases,exact_objective_lower_checks:objectiveChecks,additional_objectives_selected:selected,additional_positive_signs_recovered:recovered,previous_positive_signs_preserved:positivePreserved,mutation_rejections:mutants,zero_target_cases:skips,scope:"synthetic exact additive lower-bound/selection audit, not native model evidence"}
}

console.log(JSON.stringify(run(),null,2));
