// Node >=18. CPU-only finite replay, JSONL stdout and receipt stderr.
function generate(){
 const rows=[],stats={assertions:0,invertible_reconstruction:0,periodic_schedules:0,periodic_subset_checks:0,unidentifiable_schedules:0,multi_site_optima:0,greedy_cost_losses:0,singular_controls:0,bezout_negative_coefficients:0};
 const ok=(b,m)=>{stats.assertions++;if(!b)throw Error(m)};
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 function egcd(a,b){if(!b)return [a,1,0];const [g,u,v]=egcd(b,a%b);return [g,v,u-Math.floor(a/b)*v]}
 function bezout(xs){let g=xs[0],a=[1];for(const x of xs.slice(1)){const [h,u,v]=egcd(g,x);a=a.map(t=>t*u);a.push(v);g=h}ok(xs.reduce((s,x,i)=>s+x*a[i],0)===g&&g===xs.reduce(gcd),"Bezout identity");if(a.some(x=>x<0))stats.bezout_negative_coefficients++;return {g,coefficients:a}}
 const p=97,mod=x=>((x%p)+p)%p;let seed=0x4d435220;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const I=[1,0,0,1],Z=[0,0,0,0],mul=(a,b)=>[mod(a[0]*b[0]+a[1]*b[2]),mod(a[0]*b[1]+a[1]*b[3]),mod(a[2]*b[0]+a[3]*b[2]),mod(a[2]*b[1]+a[3]*b[3])],eq=(a,b)=>a.every((x,i)=>x===b[i]),det=a=>mod(a[0]*a[3]-a[1]*a[2]);
 function scalarPower(a,n){let x=1;while(n){if(n%2)x=mod(x*a);a=mod(a*a);n=Math.floor(n/2)}return x}
 function inverse(a){const d=det(a);ok(d!==0,"invertible");const s=scalarPower(d,p-2),b=[a[3],-a[1],-a[2],a[0]].map(x=>mod(x*s));ok(eq(mul(a,b),I)&&eq(mul(b,a),I),"inverse check");return b}
 function pow(a,n){if(n<0){a=inverse(a);n=-n}let b=I;while(n){if(n%2)b=mul(b,a);a=mul(a,a);n=Math.floor(n/2)}return b}
 function record(id,family,input,target,proof_hint,evidence){rows.push({id,family,input,target,proof_hint,evidence,provenance:"MathCan original MCR-20 synthetic power-schedule exercises",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false})}
 const schedules=[[6,10,15],[16,17],[4,8],[6,10],[12,18,30],[9,15,25],[8,12,20],[2,3],[15,21,35],[7,14],[10,21,35],[16,24,36]];
 for(let i=0;i<96;i++){
   const times=i<48?schedules[i%schedules.length]:Array.from({length:2+i%4},()=>2+rnd(39));
   const {g,coefficients}=bezout(times);
   let B;do{B=Array.from({length:4},()=>rnd(p))}while(!det(B));
   const obs=times.map(t=>pow(B,t)),reconstructed=obs.reduce((a,M,j)=>mul(a,pow(M,coefficients[j])),I);
   ok(eq(reconstructed,pow(B,g)),"matrix gcd reconstruction");
   ok(obs.every((M,j)=>eq(pow(reconstructed,times[j]/g),M)),"forward reconstruction");
   // For g even an explicit distinct alias is -B; for odd g use a scalar root
   // when gcd(g,p-1)>1. No claim of an alias when this field lacks roots.
   let alias=null;const root=Array.from({length:p-2},(_,j)=>j+2).find(c=>scalarPower(c,g)===1);
   if(root){const C=B.map(v=>mod(root*v));ok(!eq(B,C)&&times.every((t,j)=>eq(pow(C,t),obs[j])),"nontrivial root alias");alias={scalar:root,matrix:C}}
   stats.invertible_reconstruction++;
   record(`MCR20-I-${i+1}`,"invertible_power_schedule",{field:p,dimension:2,times,observed_powers:obs,order:"row-major"},{gcd:g,bezout_coefficients:coefficients,reconstructed_gcd_power:reconstructed,original_matrix_uniquely_recovered:g===1,explicit_alias:alias},"Use signed powers of the observed matrices and Bézout coefficients; for equal observations all common factors commute. If gcd=1 the reconstructed matrix is the original.","exact modular inverses, signed matrix powers and two-way reconstruction; real/abstract group theorem separate");
 }
 const pop=x=>{let n=0;while(x){n+=x&1;x>>=1}return n};
 for(let i=0;i<80;i++){
   const period=[6,8,12,16,24,30,32,48,60,96][i%10],terminal=i%5===0?period:period*(1+i%3),N=6+i%3;
   let times,costs;
   if(i%5===0){times=Array.from({length:N},(_,j)=>2*(j+1));if(period%2!==0)throw Error("infeasible design requires even period")}
   else if(i%5===1&&period%6===0){times=[2,3,...Array.from({length:N-2},(_,j)=>6*(j+1))]}
   else times=Array.from({length:N},()=>2+rnd(60));
   costs=times.map(()=>1+rnd(9));
   const initial=gcd(period,terminal),all=(1<<N)-1,full=times.reduce(gcd,initial);
   let best=Infinity,bestMasks=[],bestCount=Infinity,counts=[];
   for(let mask=0;mask<=all;mask++){
     let h=initial,c=0;for(let j=0;j<N;j++)if(mask&(1<<j)){h=gcd(h,times[j]);c+=costs[j]}
     const aliases=Array.from({length:period},(_,a)=>a).filter(a=>modPeriod(a*terminal,period)===0&&times.every((t,j)=>!(mask&(1<<j))||modPeriod(a*t,period)===0));
     ok(aliases.length===h&&aliases.every((a,j)=>a===j*(period/h)),"root alias class");
     if(h===1){bestCount=Math.min(bestCount,pop(mask));if(c<best){best=c;bestMasks=[mask]}else if(c===best)bestMasks.push(mask)}
     counts.push(h);stats.periodic_subset_checks++;
   }
   // Weighted dynamic program over gcd states, independent of subset enumeration.
   let D=new Map([[initial,{cost:0,mask:0}]]);
   for(let j=0;j<N;j++){const next=new Map(D);for(const [h,entry] of D){const z=gcd(h,times[j]),v=entry.cost+costs[j];if(!next.has(z)||v<next.get(z).cost)next.set(z,{cost:v,mask:entry.mask|(1<<j)})}D=next}
   const dp=D.get(1)||null;
   ok((dp?.cost??Infinity)===best&&(!dp||bestMasks.includes(dp.mask)),"gcd DP vs subset enumeration");
   // Greedy rank surrogate: maximal gcd reduction per unit cost.
   let h=initial,greedy=0,total=0;
   while(h>1){let ix=-1,gain=0;for(let j=0;j<N;j++)if(!(greedy&(1<<j))){const u=(h-gcd(h,times[j]))/costs[j];if(u>gain){gain=u;ix=j}}if(ix<0)break;h=gcd(h,times[ix]);greedy|=1<<ix;total+=costs[ix]}
   ok(h===full,"greedy residual gcd");if(dp){ok(total>=best,"greedy below optimum");if(total>best)stats.greedy_cost_losses++;if(bestCount>1)stats.multi_site_optima++}else stats.unidentifiable_schedules++;
   stats.periodic_schedules++;
   record(`MCR20-P-${i+1}`,"periodic_sensor_schedule",{period,terminal_time:terminal,candidate_times:times,costs,index_base:0,mask_convention:"bit j selects candidate j"},{initial_alias_class_size:initial,all_sites_alias_class_size:full,subset_alias_sizes:counts,minimum_cost:dp?best:null,minimum_sensor_count:Number.isFinite(bestCount)?bestCount:null,optimal_masks:bestMasks,dp_witness:dp,greedy:{mask:greedy,cost:total,remaining_alias_class:h}},"Two q-th roots are indistinguishable exactly when their index difference times each observation time is divisible by q. The residual class size is a gcd. Dynamic programming over divisors minimizes cost; exhaustive subsets check it.","exact integer gcd/alias enumeration and weighted dynamic programming cross-check");
 }
 function modPeriod(a,m){return ((a%m)+m)%m}
 for(let i=0;i<16;i++){
   const B=[0,i+1,0,0],C=[0,0,i+1,0],times=[2+i,3+i],g=times.reduce(gcd);
   ok(!eq(B,C)&&g===1&&times.every(t=>eq(pow(B,t),pow(C,t)))&&eq(pow(B,2),Z),"singular counterexample");
   stats.singular_controls++;
   record(`MCR20-Z-${i+1}`,"singular_power_schedule_obstruction",{field:p,dimension:2,B,C,times},{gcd:g,equal_observed_powers:true,matrices_equal:false,nilpotency_index:2},"Both distinct matrices square to zero, and the coprime observations start at two or later. Signed power reconstruction requires invertibility.","explicit distinct square-zero matrices and exact powered observations");
 }
 ok(rows.length===192&&new Set(rows.map(r=>r.id)).size===192,"record count");
 return {rows,stats};
}
const result=generate();
for(const row of result.rows)console.log(JSON.stringify(row));
console.error(JSON.stringify(result.stats,null,2));
