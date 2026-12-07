// Node >=18, no dependencies. JSONL stdout; receipt stderr.
function generate(){
 const rows=[],stats={assertions:0,degeneration:{cases:0,full_simplex:0,proper_skeleton:0,boundary_entries:0},cohomology:{cases:0,complex_field_pairs:0,exact:0,closed_nonexact:0,nonclosed:0,cycle_witnesses:0,triangle_witnesses:0,torsion_controls:0}};
 const ok=(v,msg)=>{stats.assertions++;if(!v)throw Error(msg)};
 const mod=(x,p)=>((x%p)+p)%p;
 const same=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 function* comb(n,k,s=0,a=[]){if(!k){yield a;return}for(let i=s;i<=n-k;i++)yield* comb(n,k-1,i+1,[...a,i])}
 function binom(n,k){return k<0||k>n?0:[...comb(n,k)].length}
 function key(x){return x.join(",")}
 function rec(id,family,input,target,proof_hint,evidence){rows.push({id,family,input,target,proof_hint,evidence,provenance:"MathCan original synthetic MCR-09/10; resolution-inspired",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false})}
 function inv(x,p){for(let i=1;i<p;i++)if(mod(x*i,p)===1)return i;throw Error("noninvertible")}
 function rref(A,n,p){
   const M=A.map(r=>r.map(x=>mod(x,p)));let k=0;const piv=[];
   for(let j=0;j<n&&k<M.length;j++){let i=k;while(i<M.length&&!M[i][j])i++;if(i===M.length)continue;
     [M[k],M[i]]=[M[i],M[k]];const a=inv(M[k][j],p);M[k]=M[k].map(v=>mod(v*a,p));
     for(let i=0;i<M.length;i++)if(i!==k&&M[i][j]){const b=M[i][j];M[i]=M[i].map((v,l)=>mod(v-b*M[k][l],p))}
     piv.push(j);k++;
   }return {M,piv};
 }
 const rank=(A,n,p)=>rref(A,n,p).piv.length;
 function nullspace(A,n,p){const {M,piv}=rref(A,n,p),B=[];for(let j=0;j<n;j++)if(!piv.includes(j)){const v=Array(n).fill(0);v[j]=1;for(let k=0;k<piv.length;k++)v[piv[k]]=mod(-M[k][j],p);B.push(v)}return B}
 const mv=(A,x,p)=>A.map(r=>mod(r.reduce((s,a,i)=>s+a*x[i],0),p));
 function transpose(A,n){return Array.from({length:n},(_,i)=>A.map(r=>r[i]))}
 function complex(facets){
   const sets=[];
   for(const f0 of facets){const f=[...new Set(f0)].sort((a,b)=>a-b);ok(f.length===f0.length&&f.length>0,"invalid facet");
     for(let k=1;k<=f.length;k++){if(!sets[k-1])sets[k-1]=new Map();for(const ix of comb(f.length,k)){const a=ix.map(i=>f[i]);sets[k-1].set(key(a),a)}}
   }
   return sets.map(m=>[...m.values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0}));
 }
 function boundaries(C){
   const D=[[]];
   for(let k=1;k<C.length;k++){const ids=new Map(C[k-1].map((s,i)=>[key(s),i])),A=Array.from({length:C[k-1].length},()=>Array(C[k].length).fill(0));
     for(let j=0;j<C[k].length;j++)for(let i=0;i<C[k][j].length;i++){const face=C[k][j].filter((_,l)=>l!==i),r=ids.get(key(face));ok(r!==undefined,"missing face");A[r][j]=i%2?-1:1}
     D.push(A);
   }return D;
 }
 function homology(C,D,p){
   const n=C.map(a=>a.length),r=[0,...D.slice(1).map((A,i)=>rank(A,n[i+1],p)),0];
   for(let k=2;k<C.length;k++)for(const col of transpose(D[k],n[k]))ok(mv(D[k-1],col,p).every(x=>x===0),"boundary square nonzero");
   const b=n.map((m,k)=>m-r[k]-r[k+1]);ok(b.every(x=>x>=0),"negative Betti");
   const alt=a=>a.reduce((s,x,i)=>s+(i%2?-x:x),0);ok(alt(n)===alt(b),"Euler disagreement");return {n,ranks:r.slice(0,-1),betti:b,euler:alt(n)};
 }
 // Independent combinatorial skeleton formula and exact modular boundary ranks.
 for(let n=2;n<=7;n++)for(let k=0;k<n;k++){
   const facets=[...comb(n,k+1)],C=complex(facets),D=boundaries(C);
   const generic=Array.from({length:n},(_,j)=>binom(n-1,j));
   for(const p of [2,3,5]){
     const h=homology(C,D,p),want=Array(k+1).fill(0);want[0]=1;
     if(k<n-1)want[k]+=binom(n-1,k+1);
     ok(same(h.betti,want),"simplex skeleton Betti formula");
     ok(h.n.every((x,j)=>x===binom(n,j+1)),"face count");
     stats.degeneration.cases++;stats.degeneration[k===n-1?"full_simplex":"proper_skeleton"]++;
     stats.degeneration.boundary_entries+=D.slice(1).reduce((s,A)=>s+A.length*(A[0]?.length||0),0);
     rec(`MCR09-N${n}-K${k}-P${p}`,"normal_crossing_incidence",{n,field:p,retained_skeleton_dimension:k,family:"complex product x_1*...*x_n=t",interpretation:k===n-1?"full dual intersection complex":"abstract truncated incidence complex; not the central fiber"},{generic_fiber_betti:generic,central_fiber_betti:[1],generic_fiber_euler:0,central_fiber_euler:1,incidence:h,face_counts:h.n},"For t nonzero eliminate the final coordinate, then retract C* to S1. Contract the central union by scaling. The full dual complex is a simplex. For its k-skeleton use exact simplicial boundaries and the simplex contraction; truncation affects only the top reduced Betti number.","oriented boundary matrices, modular row reduction, boundary-square and Euler checks against the skeleton formula");
   }
 }
 // Closed finite complexes with known algebraic controls.
 const torus=[];const id=(i,j)=>((i+3)%3)*3+(j+3)%3;
 for(let i=0;i<3;i++)for(let j=0;j<3;j++){const a=id(i,j),b=id(i+1,j),c=id(i+1,j+1),d=id(i,j+1);torus.push([a,b,c],[a,c,d])}
 const annulus=[];for(let i=0;i<4;i++){const j=(i+1)%4;annulus.push([i,j,4+j],[i,4+j,4+i])}
 const rp2=[[1,2,3],[1,2,4],[1,3,5],[1,4,6],[1,5,6],[2,3,6],[2,4,5],[2,5,6],[3,4,5],[3,4,6]].map(f=>f.map(x=>x-1));
 const cycle=n=>Array.from({length:n},(_,i)=>[i,(i+1)%n]);
 const complexes=[
  ["cycle3",cycle(3),[1,1]],["cycle4",cycle(4),[1,1]],["cycle5",cycle(5),[1,1]],["cycle6",cycle(6),[1,1]],
  ["filled_triangle",[[0,1,2]],[1,0,0]],["tetrahedron_boundary",[...comb(4,3)],[1,0,1]],
  ["two_triangle_disk",[[0,1,2],[0,2,3]],[1,0,0]],["annulus",annulus,[1,1,0]],["periodic_torus",torus,[1,2,1]],
  ["six_vertex_projective_plane",rp2,null],["disjoint_cycle_and_edge",[...cycle(4),[4,5]],[2,1]],
  ["wedge_two_cycles",[[0,1],[1,2],[0,2],[0,3],[3,4],[0,4]],[1,2]]
 ];
 function forestCertificate(V,E,a,p){
   const N=V.length,adj=Array.from({length:N},()=>[]);const vid=new Map(V.map((v,i)=>[v[0],i]));
   for(let i=0;i<E.length;i++){const [u,v]=E[i].map(x=>vid.get(x));adj[u].push([v,i,1]);adj[v].push([u,i,-1])}
   const f=Array(N).fill(null),tree=Array.from({length:N},()=>[]);let comps=0;
   for(let r=0;r<N;r++)if(f[r]===null){comps++;f[r]=0;const queue=[r];for(let h=0;h<queue.length;h++){const u=queue[h];for(const [v,i,sign] of adj[u])if(f[v]===null){f[v]=mod(f[u]+sign*a[i],p);tree[u].push([v,i,sign]);tree[v].push([u,i,-sign]);queue.push(v)}}}
   const residual=E.map(([u,v],i)=>mod(a[i]-f[vid.get(v)]+f[vid.get(u)],p));const bad=residual.findIndex(x=>x!==0);
   if(bad<0)return {exact:true,potential:f,component_count:comps,residual};
   const [u,v]=E[bad].map(x=>vid.get(x));const prev=new Map([[v,null]]),queue=[v];
   for(let h=0;h<queue.length&&!prev.has(u);h++){const x=queue[h];for(const [y,i,sign] of tree[x])if(!prev.has(y)){prev.set(y,[x,i,sign]);queue.push(y)}}
   ok(prev.has(u),"missing forest path");let x=u;const back=[];
   while(x!==v){const [z,i,sign]=prev.get(x);back.push({edge:i,sign});x=z}
   const path=[{edge:bad,sign:1},...back.reverse()];
   const integral=mod(path.reduce((s,t)=>s+t.sign*a[t.edge],0),p);
   ok(integral===residual[bad]&&integral!==0,"cycle integral");
   let curr=u;for(const {edge,sign} of path){const [x,y]=E[edge].map(z=>vid.get(z));ok(curr===(sign===1?x:y),"cycle orientation");curr=sign===1?y:x}ok(curr===u,"not a cycle");
   return {exact:false,component_count:comps,potential:f,residual,cycle:{oriented_edges:path,integral}};
 }
 for(const [name,facets,want] of complexes){
   const C=complex(facets),D=boundaries(C),V=C[0],E=C[1],T=C[2]||[],d0=transpose(D[1],E.length),d1=T.length?transpose(D[2],T.length):[];
   for(const p of [2,3,5]){
     const h=homology(C,D,p),expected=want|| (p===2?[1,1,1]:[1,0,0]);ok(same(h.betti,expected),"known complex homology "+name+" p="+p+" got "+h.betti);
     const N=E.length,im=transpose(d0,V.length),ker=nullspace(d1,N,p),B=im.slice();let R=rank(B,N,p),basis=[];
     for(const v of ker){ok(mv(d1,v,p).every(x=>x===0),"kernel vector");const r=rank([...B,v],N,p);if(r>R){B.push(v);basis.push(v);R=r}}
     ok(basis.length===h.betti[1]&&R===ker.length,"H1 basis dimension");
     stats.cohomology.complex_field_pairs++;
     if(name==="six_vertex_projective_plane")stats.cohomology.torsion_controls++;
     const potential=V.map((v,i)=>mod(v[0]*v[0]+i+1,p)),exact=mv(d0,potential,p);
     const tests=[["exact",exact]];
     if(basis.length)tests.push(["closed_nonexact",basis[0]]);
     if(T.length){const k=d1[0].findIndex(x=>x!==0),a=Array(N).fill(0);a[k]=1;tests.push(["nonclosed",a])}
     for(const [label,a] of tests){
       const defect=mv(d1,a,p),closed=defect.every(x=>x===0),f=forestCertificate(V,E,a,p),isExact=rank([...im,a],N,p)===rank(im,N,p);
       ok(isExact===f.exact,"forest/image disagreement");ok(f.component_count===h.betti[0],"component count");
       const status=f.exact?"exact":closed?"closed_nonexact":"nonclosed";ok(label===status,"wrong cohort");
       if(f.exact)ok(same(mv(d0,f.potential,p),a),"potential witness");
       const triangle=closed?null:{index:defect.findIndex(x=>x!==0),value:defect.find(x=>x!==0)};
       if(triangle)stats.cohomology.triangle_witnesses++;
       if(f.cycle)stats.cohomology.cycle_witnesses++;
       // Gauge shift by an exact cochain must preserve all obstructions.
       const shifted=a.map((x,i)=>mod(x+exact[i],p)),g=forestCertificate(V,E,shifted,p);
       ok(same(mv(d1,shifted,p),defect)&&g.exact===f.exact,"gauge invariance");
       if(f.cycle)ok(g.cycle.integral===f.cycle.integral,"cycle gauge invariance");
       stats.cohomology.cases++;stats.cohomology[status]++;
       rec(`MCR10-${name}-P${p}-${label}`,"finite_cech_cocycle",{complex:name,facets,field:p,edge_order:E,triangle_order:T,cochain:a,orientation:"vertices increasing"},{status,betti:h.betti,cocycle_defects:defect,h1_basis:basis,forest_certificate:f,triangle_witness:triangle},"Compute d1*d0=0. A closed edge cochain is exact iff a spanning forest potential extends consistently across every edge. A nonzero fundamental cycle integral certifies nonexactness. A nonzero triangle integral certifies failure of closure.","modular image and kernel ranks, independent forest potentials, oriented cycle and triangle witnesses, exact gauge-shift controls");
     }
   }
 }
 ok(new Set(rows.map(r=>r.id)).size===rows.length,"duplicate ids");
 return {rows,stats};
}
const result=generate();
for(const row of result.rows)console.log(JSON.stringify(row));
console.error(JSON.stringify(result.stats,null,2));
