// Node >=18. CPU-only; JSONL stdout, exact finite receipt stderr.
function generate(){
 const rows=[],stats={assertions:0,chains:0,shared_rank_one:0,latent_reductions:0,jordan_cases:0,partitions:0,derivative_rank_checks:0,centralizer_checks:0,jet_checks:0,regular_nilpotent_thresholds:0,zero_matrix_thresholds:0,by_nilpotency_index:{},jet_order_histogram:{}};
 const ok=(v,msg)=>{stats.assertions++;if(!v)throw Error(msg)};
 const p=101,mod=x=>((x%p)+p)%p;
 let seed=0x4d4352df;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const rat=(a,b)=>{const g=gcd(a,b);return b/g===1?String(a/g):`${a/g}/${b/g}`};
 const mat=(r,c,f=()=>0)=>({r,c,v:Array.from({length:r},(_,i)=>Array.from({length:c},(_,j)=>mod(f(i,j))))});
 const zero=(r,c)=>mat(r,c),I=n=>mat(n,n,(i,j)=>Number(i===j)),rand=(r,c)=>mat(r,c,()=>rnd(p)),unit=(r,c,a,b)=>mat(r,c,(i,j)=>Number(i===a&&j===b));
 const same=(A,B)=>A.r===B.r&&A.c===B.c&&A.v.every((r,i)=>r.every((x,j)=>x===B.v[i][j]));
 const add=(A,B,s=1)=>{ok(A.r===B.r&&A.c===B.c,"shape add");return mat(A.r,A.c,(i,j)=>A.v[i][j]+s*B.v[i][j])};
 const scale=(A,s)=>mat(A.r,A.c,(i,j)=>s*A.v[i][j]);
 const mul=(A,B)=>{ok(A.c===B.r,"shape multiply");return mat(A.r,B.c,(i,j)=>A.v[i].reduce((s,x,l)=>s+x*B.v[l][j],0))};
 const pow=(A,k)=>{let R=I(A.r);for(let j=0;j<k;j++)R=mul(R,A);return R};
 const flat=A=>A.v.flat();
 const inv=x=>{for(let j=1;j<p;j++)if(mod(x*j)===1)return j;throw Error("singular")};
 function elimination(A,n){const M=A.map(r=>r.slice());let k=0;for(let j=0;j<n&&k<M.length;j++){let i=k;while(i<M.length&&!M[i][j])i++;if(i===M.length)continue;[M[i],M[k]]=[M[k],M[i]];const u=inv(M[k][j]);M[k]=M[k].map(x=>mod(x*u));for(let l=0;l<M.length;l++)if(l!==k&&M[l][j]){const t=M[l][j];M[l]=M[l].map((x,c)=>mod(x-t*M[k][c]))}k++}return {k,M}}
 const rank=A=>elimination(A.v,A.c).k;
 function gl(n){const L=mat(n,n,(i,j)=>i===j?1:i>j?rnd(p):0),U=mat(n,n,(i,j)=>i===j?1+rnd(p-1):i<j?rnd(p):0);return mul(L,U)}
 function inverse(A){const {k,M}=elimination(A.v.map((r,i)=>[...r,...I(A.r).v[i]]),A.r);ok(k===A.r,"inverse rank");const B=mat(A.r,A.c,(i,j)=>M[i][A.c+j]);ok(same(mul(A,B),I(A.r))&&same(mul(B,A),I(A.r)),"inverse witness");return B}
 const rec=(id,family,input,target,proof_hint,evidence)=>rows.push({id,family,input,target,proof_hint,evidence,provenance:"MathCan original synthetic MCR-11D/E/F; resolution-inspired algebra and local analysis",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false});
 for(let d=2;d<=5;d++)for(let L=2;L<=6;L++)for(let z=0;z<=L-1;z++){
   // Each overlap uses disjoint variables, u_i=e_0 and v_(i+1)=(0,1,...) or (1,1,...).
   const us=Array.from({length:L},()=>unit(d,1,0,0)),vs=Array.from({length:L},(_,i)=>mat(1,d,(_,j)=>j===0?Number(i===0||i>z):j===1?1:rnd(3)));
   const G=gl(d),Gi=inverse(G);
   const U=us.map(u=>mul(G,u)),V=vs.map(v=>mul(v,Gi)),A=U.map((u,i)=>mul(u,V[i]));
   const overlaps=Array.from({length:L-1},(_,i)=>mul(V[i+1],U[i]).v[0][0]),prod=overlaps.reduce((a,b)=>mod(a*b),1);
   let P=I(d);for(const M of A)P=mul(M,P);
   ok(same(P,scale(mul(U[L-1],V[0]),prod)),"rank-one chain identity");
   ok(overlaps.filter(x=>x===0).length===z,"zero overlap count");
   // Jacobian of all overlaps with respect to disjoint v_(i+1) coordinates.
   const J=mat(L-1,(L-1)*d,(i,j)=>Math.floor(j/d)===i?U[i].v[j%d][0]:0);
   ok(rank(J)===L-1,"overlap submersion");
   stats.chains++;
   rec(`MCR11D-C-${d}-${L}-${z}`,"independent_rank_one_chain",{ambient_dimension:d,length:L,field:p,U:U.map(x=>x.v),V:V.map(x=>x.v),zero_overlap_count:z},{overlaps,product:P.v,overlap_jacobian_rank:L-1,real_local_model:z?{threshold:"1/2",divergence_order:z}:{threshold:"infinity",divergence_order:0}},"Multiply rank-one factors; each internal overlap depends on its own pair of variables. At nonzero factors its derivative is nonzero. Use independent overlap coordinates and the monomial integral theorem.","exact finite-field product and Jacobian rank; analytic local threshold separately proved");
 }
 for(let d=2;d<=6;d++)for(let k=2;k<=9;k++){
   const G=gl(d),Gi=inverse(G),u=mul(G,unit(d,1,0,0)),v=mul(unit(1,d,0,1),Gi),A=mul(u,v),a=mul(v,u).v[0][0];
   ok(a===0&&same(pow(A,k),scale(A,mod(a**(k-1)))),"rank-one power at nilpotent");
   const u1=add(u,rand(d,1)),v1=add(v,rand(1,d)),B=mul(u1,v1),b=mul(v1,u1).v[0][0];
   let w=1;for(let i=1;i<k;i++)w=mod(w*b);
   ok(same(pow(B,k),scale(B,w)),"rank-one power on perturbation");
   stats.shared_rank_one++;
   rec(`MCR11D-S-${d}-${k}`,"shared_rank_one_power",{d,k,field:p,u:u.v,v:v.v,perturbed_u:u1.v,perturbed_v:v1.v},{base_overlap:a,perturbed_overlap:b,perturbed_power:pow(B,k).v,real_local_threshold:rat(1,2*(k-1)),divergence_order:1},"A^k=(v^T u)^(k-1)uv^T. Nonzero factors make the scalar overlap a transverse coordinate; the norm of the outer product is locally a positive unit.","exact finite-field products and powers; real submersion argument separate");
 }
 for(let r=1;r<=3;r++)for(let d=2*r;d<=2*r+2;d++)for(let k=2;k<=6;k++){
   const C=mat(r,r,(i,j)=>Number(j===i+1)),U0=mat(d,r,(i,j)=>Number(i===j)),V0=mat(r,d,(i,j)=>j<r?C.v[i][j]:Number(j===r+i)),G=gl(d),Gi=inverse(G),U=mul(G,U0),V=mul(V0,Gi);
   ok(rank(U)===r&&rank(V)===r&&same(mul(V,U),C),"full factor ranks");
   ok(same(pow(mul(U,V),k),mul(mul(U,pow(C,k-1)),V)),"latent power reduction");
   // d(VU)/dV; surjective because U has a left inverse.
   const cols=[];for(let i=0;i<r;i++)for(let j=0;j<d;j++)cols.push(flat(mul(unit(r,d,i,j),U)));
   const J=mat(r*r,cols.length,(i,j)=>cols[j][i]);ok(rank(J)===r*r,"latent submersion");
   let local=null;
   if(k-1>=r){
     if(r===1)local={threshold:rat(1,2*(k-1)),order:1};
     else if(r===2){const l=k-1,a=3*l,b=4*(l-1);local={threshold:a<=b?rat(3,2*(l-1)):rat(2,l),order:a===b?2:1}}
     else if(k-1===r)local={threshold:rat(r,2),order:1};
     else if(k-1===r+1)local={threshold:rat((r-1)*(r+1)+1,2*(r+1)),order:1};
   }else local={threshold:"infinity",order:0};
   stats.latent_reductions++;
   rec(`MCR11D-L-${d}-${r}-${k}`,"full_rank_latent_power",{d,r,k,field:p,U:U.v,V:V.v},{latent_matrix:C.v,latent_submersion_rank:r*r,power:pow(mul(U,V),k).v,real_local_formula:local},"Full column/row rank bounds the outer norm factors above and below. VU is a local submersion. Reduce the loss to the latent power; use only covered latent thresholds.","exact field ranks, product identities and submersion witness; real norm comparison separate");
 }
 function* partitions(n,max=n){if(n===0){yield [];return}for(let h=Math.min(n,max);h>=1;h--)for(const q of partitions(n-h,h))yield [h,...q]}
 function jordan(parts){const d=parts.reduce((a,b)=>a+b,0),N=zero(d,d);let a=0;for(const h of parts){for(let j=0;j<h-1;j++)N.v[a+j][a+j+1]=1;a+=h}return N}
 function jet(A,H,k){let P=[I(A.r)];for(let i=0;i<k;i++){const Q=Array.from({length:i+2},()=>zero(A.r,A.c));for(let j=0;j<P.length;j++){Q[j]=add(Q[j],mul(P[j],A));Q[j+1]=add(Q[j+1],mul(P[j],H))}P=Q}return P}
 for(let d=1;d<=6;d++)for(const parts of partitions(d)){
   const h=parts[0],N=jordan(parts),H=unit(d,d,h-1,0),dim=d*d;
   stats.partitions++;
   ok(same(pow(N,h),zero(d,d))&&!same(pow(N,h-1),zero(d,d)),"nilpotency index");
   const cc=[];for(let i=0;i<d;i++)for(let j=0;j<d;j++){const X=unit(d,d,i,j);cc.push(flat(add(mul(N,X),mul(X,N),-1)))}
   const C=mat(dim,dim,(i,j)=>cc[j][i]),centralizer=parts.reduce((s,a)=>s+parts.reduce((t,b)=>t+Math.min(a,b),0),0);
   ok(dim-rank(C)===centralizer,"centralizer dimension");stats.centralizer_checks++;
   const powers=Array.from({length:2*h+3},(_,k)=>pow(N,k));
   for(let k=Math.max(2,h);k<=2*h+2;k++){
     const cols=[];for(let i=0;i<d;i++)for(let j=0;j<d;j++){const E=unit(d,d,i,j);let J=zero(d,d);for(let l=0;l<k;l++)J=add(J,mul(mul(powers[l],E),powers[k-1-l]));cols.push(flat(J))}
     const D=mat(dim,dim,(i,j)=>cols[j][i]),want=parts.reduce((s,a)=>s+parts.reduce((t,b)=>t+Math.max(0,a+b-k),0),0);
     ok(rank(D)===want,"Jordan derivative rank");stats.derivative_rank_checks++;
     // Word-length lower bound and sharp cyclic perturbation.
     const q=Math.floor(k/h),P=jet(N,H,k),first=P.findIndex(A=>!same(A,zero(d,d)));
     ok(first===q,"sharp jet order");ok(P.slice(0,q).every(A=>same(A,zero(d,d))),"vanishing lower jets");
     // Random direction also obeys universal lower bound; genericity is a written real-polynomial argument.
     const X=rand(d,d),R=jet(N,X,k);
     ok(R.slice(0,q).every(A=>same(A,zero(d,d))),"universal lower jets");
     const direct=R.reduce((a,b)=>add(a,b),zero(d,d));ok(same(direct,pow(add(N,X),k)),"jet replay at t=1");
     const pred=mul(D,mat(dim,1,i=>flat(X)[i]));ok(flat(R[1]).every((v,i)=>v===pred.v[i][0]),"Jacobian/jet agreement");
     stats.jet_checks++;stats.jordan_cases++;stats.by_nilpotency_index[h]=(stats.by_nilpotency_index[h]||0)+1;stats.jet_order_histogram[q]=(stats.jet_order_histogram[q]||0)+1;
     let local=null;
     if(parts.length===1){
       if(k===h){local={threshold:rat(h,2),order:1};stats.regular_nilpotent_thresholds++}
       else if(k===h+1){local={threshold:rat((h-1)*(h+1)+1,2*(h+1)),order:1};stats.regular_nilpotent_thresholds++}
     }
     if(d===1&&local===null){local={threshold:rat(1,2*k),order:1};stats.zero_matrix_thresholds++}
     rec(`MCR11EF-J-${parts.join("_")}-${k}`,"nilpotent_jordan_power",{partition:parts,k,dimension:d,field:p,N:N.v,sharp_perturbation:H.v,other_perturbation:X.v},{nilpotency_index:h,centralizer_dimension:centralizer,orbit_dimension:dim-centralizer,jacobian_rank:want,lowest_possible_directional_order:q,sharp_jet_coefficient:P[q].v,random_direction_first_nonzero:R.findIndex(A=>!same(A,zero(d,d))),real_local_threshold:local},"For k>=h split derivative into rectangular Jordan block pairs. Each input entry produces a constant diagonal; the number of independent diagonals is max(s+t-k,0). A word with j H factors can have at most (j+1)(h-1) N factors; the cyclic closing perturbation attains floor(k/h). Use regular companion coefficients for covered local integrals.","exact modular commutator/Jacobian ranks and matrix polynomial jet expansion; general real proofs and local analytic claims separate");
   }
 }
 ok(new Set(rows.map(r=>r.id)).size===rows.length,"duplicate ids");
 return {rows,stats};
}
const result=generate();
for(const row of result.rows)console.log(JSON.stringify(row));
console.error(JSON.stringify(result.stats,null,2));
