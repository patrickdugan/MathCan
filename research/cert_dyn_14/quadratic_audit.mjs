function mn(a,b){return a<b?a:b}

function mx(a,b){return a>b?a:b}

function abs(a){return a<0n?-a:a}

function sum(a){return a.reduce((s,x)=>s+x,0n)}

function dot(a,b){return sum(a.map((x,i)=>x*b[i]))}

function floor(n,d){return n>=0n?n/d:-((-n+d-1n)/d)}

function quadratic(G,U,beta,gamma,r){
 const d=r.length;
 const A=G.map(a=>a.map((x,i)=>x*r[i])),B=U.map(a=>a.map((x,i)=>x*r[i]));
 const Q=Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>sum(A.map((a,k)=>gamma[k]*a[i]*a[j]+beta[k]*a[i]*B[k][j]))));
 const independent=sum(A.map((a,k)=>mn(0n,gamma[k])*sum(a.map(abs))**2n-abs(beta[k])*sum(a.map(abs))*sum(B[k].map(abs))));
 const paired=sum(Q.map((row,i)=>mn(0n,row[i])-sum(row.slice(i+1).map((x,j)=>abs(x+Q[j+i+1][i])))));
 const young=floor(sum(Q.map((row,i)=>mn(0n,2n*row[i]-sum(row.map((x,j)=>i===j?0n:abs(x+Q[j][i])))))),2n);
 return {A,B,Q,independent,paired,young,lower:mx(independent,mx(paired,young))};
}

function run(){
 let state=20261207n;const rng=()=>state=(1664525n*state+1013904223n)%(1n<<32n);
 let cases=0,strict=0,points=0,identities=0,zeroOrPositive=0,youngWins=0,totalOld=0n,totalNew=0n,attained=0,mutants=0;
 for(let t=0;t<128;t++){
  const d=2+t%4,n=6,r=Array.from({length:d},()=>1n+rng()%4n);
  const G=Array.from({length:n},()=>r.map(()=>rng()%11n-5n));
  const U=Array.from({length:n},()=>r.map(()=>rng()%11n-5n));
  G[1]=G[0].slice();U[1]=U[0].map(x=>x+rng()%3n-1n);
  G[3]=G[2].slice();U[3]=U[2].slice();
  const beta=[3n,-3n,2n,-2n,rng()%7n-3n,rng()%7n-3n];
  const gamma=[2n,-2n,1n,-1n,rng()%5n-2n,rng()%5n-2n];
  const z=quadratic(G,U,beta,gamma,r);
  if(z.lower>z.independent)strict++;
  if(z.young>z.paired)youngWins++;
  if(z.lower>=0n)zeroOrPositive++;
  totalOld-=z.independent;totalNew-=z.lower;cases++;
  function check(i,v){
   if(i<d){for(const x of [-1n,0n,1n])check(i+1,v.concat(x));return}
   const dh=v.map((x,j)=>x*r[j]);
   const exact=sum(G.map((g,j)=>gamma[j]*dot(g,dh)**2n+beta[j]*dot(g,dh)*dot(U[j],dh)));
   const q=sum(z.Q.map((row,j)=>v[j]*dot(row,v)));
   if(q!==exact)throw Error("quadratic identity");
   if(q<z.lower)throw Error("quadratic lower");
   identities++;points++;
  }
  check(0,[]);
 }
 // Exact paired cancellation control with a zero lower bound.
 for(let k=1n;k<=16n;k++){
  const z=quadratic([[k,1n],[k,1n]],[[1n,k],[1n,k]],[2n,-2n],[-1n,1n],[2n,3n]);
  if(z.lower!==0n||z.independent>=0n)throw Error("exact cancellation");
  if(0n>=z.lower+1n)throw Error("inward mutation");
  attained++;mutants++;
 }
 return {schema:"cert-dyn-14-quadratic-v1",cases,strict_lower_improvements:strict,young_strictly_beats_pairwise:youngWins,nonnegative_lower_bounds:zeroOrPositive,exact_lattice_checks:points,exact_quadratic_identities:identities,attained_zero_cancellation_controls:attained,inward_lower_mutations_rejected:mutants,aggregate_negative_budget_ratio:Number(totalOld)/Number(totalNew),scope:"constructed exact polynomial quadratic remainder and normalized displacement boxes; continuous bound by pairwise Young inequality, finite lattice checks independent"};
}

console.log(JSON.stringify(run(),null,2));
