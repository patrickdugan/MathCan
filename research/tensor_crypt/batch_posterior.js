// Exhaustive posterior ambiguity for uniform GL4 masks over F2.
function run(){
  const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
  const mul=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,k)=>s^(x&b[k][j]),0)));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const inv=a=>{const n=a.length,t=a.map((r,i)=>r.concat(I(n)[i]));for(let j=0;j<n;j++){let r=j;while(r<n&&!t[r][j])r++;if(r===n)return null;[t[r],t[j]]=[t[j],t[r]];for(let i=0;i<n;i++)if(i!==j&&t[i][j])t[i]=t[i].map((x,c)=>x^t[j][c])}return t.map(r=>r.slice(n))};
  const block=(a,b)=>a.map(r=>r.concat([0,0])).concat(b.map(r=>[0,0].concat(r)));
  const s=[[0,1],[1,0]],c=[[0,1],[1,1]],p=[[1,0],[0,0]];
  const same=block(s,s),mixed=block(s,c),b=block(p,p);
  const obs=[[1,1,0,0],[0,1,1,0],[0,0,1,1],[0,0,0,1]],oi=inv(obs);
  const sa=mul(mul(obs,same),oi),ma=mul(mul(obs,mixed),oi),mb=mul(mul(obs,b),oi);
  const span=(a,k)=>{let x=0,y=0;for(let i=0;i<4;i++){x|=a[i][k]<<i;y|=a[i][k+1]<<i}return [x,y,x^y].sort((a,b)=>a-b).join(",")};
  let invertible=0,cs=0,cm=0;const first=new Map(),ordered=new Set();
  for(let x=0;x<65536;x++){
    const a=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>(x>>(4*i+j))&1));
    if(!inv(a))continue;invertible++;
    if(!eq(mul(a,b),mul(mb,a)))continue;
    if(eq(mul(a,same),mul(sa,a))){cs++;const l=span(a,0),r=span(a,2);first.set(l,(first.get(l)||0)+1);ordered.add(l+"|"+r)}
    if(eq(mul(a,mixed),mul(ma,a)))cm++;
  }
  if(invertible!==20160||cs!==6||cm!==1||first.size!==3||ordered.size!==6||[...first.values()].some(x=>x!==2))throw Error("posterior");
  return {field:2,totalMatrices:65536,invertibleMasks:invertible,consistentMasksRepeatedTypes:cs,consistentMasksMixedTypes:cm,distinctFirstLaneSubspaces:first.size,orderedDecompositions:ordered.size,firstLaneMultiplicity:[...first.values()]};
}
console.log(JSON.stringify(run(),null,2));
