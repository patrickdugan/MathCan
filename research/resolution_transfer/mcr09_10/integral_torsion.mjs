// Node >=18. Integral torsion replay, JSONL stdout and receipt stderr.
function torsion(){
 const facets=[[1,2,3],[1,2,4],[1,3,5],[1,4,6],[1,5,6],[2,3,6],[2,4,5],[2,5,6],[3,4,5],[3,4,6]].map(f=>f.map(x=>x-1)),rows=[],stats={cases:0,determinants:0,assertions:0};
 const ok=(x,m)=>{stats.assertions++;if(!x)throw Error(m)};
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){const t=a%b;a=b;b=t}return a}
 function det(A){
   stats.determinants++;const M=A.map(r=>r.map(BigInt)),n=M.length;let prev=1n,sgn=1n;
   for(let k=0;k<n-1;k++){let j=k;while(j<n&&!M[j][k])j++;if(j===n)return 0n;if(j!==k){[M[k],M[j]]=[M[j],M[k]];sgn=-sgn}
     const p=M[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<n;j++){const t=M[i][j]*p-M[i][k]*M[k][j];ok(t%prev===0n,"Bareiss nonexact");M[i][j]=t/prev}M[i][k]=0n}prev=p
   }return sgn*M[n-1][n-1];
 }
 const E=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)E.push([a,b]);
 const nonTree=E.filter(([a])=>a!==0);
 for(let removed=-1;removed<facets.length;removed++){
   const T=facets.filter((_,i)=>i!==removed);
   const counts=E.map(([u,v])=>T.filter(t=>t.includes(u)&&t.includes(v)).length);ok(counts.every(n=>n>=1),"1-skeleton changed");
   const B=nonTree.map(([u,v])=>T.map(([a,b,c])=>u===b&&v===c?1:u===a&&v===c?-1:u===a&&v===b?1:0));
   // Coordinates in the integer fundamental-cycle basis: the non-tree coefficients.
   for(let j=0;j<T.length;j++){
     const [a,b,c]=T[j],actual=E.map(([u,v])=>u===b&&v===c?1:u===a&&v===c?-1:u===a&&v===b?1:0);
     const reconstructed=Array(E.length).fill(0);
     for(let i=0;i<nonTree.length;i++){const [u,v]=nonTree[i],z=B[i][j];
       reconstructed[E.findIndex(e=>e[0]===u&&e[1]===v)]+=z;
       reconstructed[E.findIndex(e=>e[0]===0&&e[1]===u)]+=z;
       reconstructed[E.findIndex(e=>e[0]===0&&e[1]===v)]-=z;
     }
     ok(actual.every((x,i)=>x===reconstructed[i]),"cycle coordinates incorrect");
   }
   const minors=removed===-1?[det(B)]:B.map((_,i)=>det(B.filter((_,j)=>i!==j)));
   const divisor=minors.reduce(gcd,0n),r=T.length;
   ok(divisor!==0n,"rank deficiency");ok(divisor===(removed===-1?2n:1n),"unexpected determinantal divisor");
   // Additional F2 left-kernel check, independently exhaustive on 10 cycle coordinates.
   let binaryNull=0;
   for(let mask=0;mask<1024;mask++){
     if(T.every((_,j)=>B.reduce((s,row,i)=>s+row[j]*((mask>>i)&1),0)%2===0))binaryNull++;
   }
   ok(binaryNull===2,"expected one-dimensional F2 H1");
   stats.cases++;
   rows.push({id:`MCR10-Z-${removed+1}`,family:"integral_cycle_lattice",input:{vertices:[0,1,2,3,4,5],triangles:T,removed_facet:removed===-1?null:facets[removed],tree:"star at 0",non_tree_edges:nonTree},target:{cycle_boundary_matrix:B,maximal_minors:minors.map(String),determinantal_divisor:String(divisor),integral_H1:{free_rank:10-r,torsion_invariant_factors:divisor===2n?[2]:[]},integral_H2_rank:0,mod2_H1_dimension:1},proof_hint:"The star gives an integral fundamental cycle basis. The triangle boundaries generate a sublattice. The gcd of full-column-rank maximal minors equals the product of its nonzero Smith factors. A determinant of absolute value two gives Z/2; rank nine and gcd one give Z.",evidence:"integer cycle reconstruction, exact Bareiss maximal minors, exhaustive mod-2 left-kernel check",provenance:"MathCan original finite MCR-10 integral extension",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false});
 }
 return {rows,stats};
}
const result=torsion();
for(const row of result.rows)console.log(JSON.stringify(row));
console.error(JSON.stringify(result.stats,null,2));
