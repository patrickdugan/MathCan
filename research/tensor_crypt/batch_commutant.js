// Synthetic binary batch-gauge and commutant controls.
// Run: node batch_commutant.js
function run(){
  const assert=(v,m)=>{if(!v)throw Error(m)};
  const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
  const Z=n=>I(n).map(r=>r.map(()=>0));
  const mul=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,k)=>s^(x&b[k][j]),0)));
  const add=(a,b)=>a.map((r,i)=>r.map((x,j)=>x^b[i][j]));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const rank=a=>{const t=a.map(r=>r.slice());let k=0;for(let j=0;j<t[0].length&&k<t.length;j++){let r=k;while(r<t.length&&!t[r][j])r++;if(r===t.length)continue;[t[r],t[k]]=[t[k],t[r]];for(let i=k+1;i<t.length;i++)if(t[i][j])t[i]=t[i].map((x,c)=>x^t[k][c]);k++}return k};
  const inv=a=>{const n=a.length,t=a.map((r,i)=>r.concat(I(n)[i]));for(let j=0;j<n;j++){let r=j;while(r<n&&!t[r][j])r++;if(r===n)return null;[t[r],t[j]]=[t[j],t[r]];for(let i=0;i<n;i++)if(i!==j&&t[i][j])t[i]=t[i].map((x,c)=>x^t[j][c])}return t.map(r=>r.slice(n))};
  let rng=0x937e52a1;const next=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng};
  const mask=n=>{const m=I(n);for(let k=0;k<12*n;k++){let i=next()%n,j=(next()>>>12)%n;if(i===j)j=(j+1)%n;m[i]=m[i].map((v,c)=>v^m[j][c])}return m};
  const direct=blocks=>{const n=blocks.length*2,a=Z(n);blocks.forEach((m,b)=>{for(let i=0;i<2;i++)for(let j=0;j<2;j++)a[2*b+i][2*b+j]=m[i][j]});return a};
  const schmidt=(m,b)=>rank(Array.from({length:b*b},(_,p)=>Array.from({length:4},(_,q)=>m[2*Math.floor(p/b)+Math.floor(q/2)][2*(p%b)+q%2])));
  // Commutant dimension via exact binary elimination, streaming equation rows.
  const commdim=ops=>{const n=ops[0].length,piv=new Map();for(const r of ops)for(let i=0;i<n;i++)for(let j=0;j<n;j++){let row=0n;for(let k=0;k<n;k++){if(r[k][j])row^=1n<<BigInt(i*n+k);if(r[i][k])row^=1n<<BigInt(k*n+j)}while(row){const p=row.toString(2).length-1;if(!piv.has(p)){piv.set(p,row);break}row^=piv.get(p)}}return n*n-piv.size};
  const swap=[[0,1],[1,0]],cycle=[[0,1],[1,1]],p=[[1,0],[0,0]],zero=Z(2);
  // For each type, the four matrices P, AP, PA, APA span M2.
  for(const a of [swap,cycle])assert(rank([p,mul(a,p),mul(p,a),mul(mul(a,p),a)].map(x=>x.flat()))===4,"full local algebra");
  const cases=[];let checked=0,correctness=0,centralChecks=0;
  for(const counts of [[2,0],[1,1],[3,0],[2,1],[2,2],[4,2],[1,7],[4,4]]){
    const [m1,m2]=counts,b=m1+m2,n=2*b;
    const a=direct([...Array(m1).fill(swap),...Array(m2).fill(cycle)]),v=direct(Array(b).fill(p));
    const expected=m1*m1+m2*m2,baseDim=commdim([a,v]);assert(baseDim===expected,"base commutant");
    const encodedDims=[],schmidtRanks=[],projectorRanks=[];
    for(let t=0;t<6;t++){
      const e=mask(n),f=mask(n),ei=inv(e),fi=inv(f);assert(ei&&fi,"invertible mask");
      const base=mul(f,ei),baseInv=inv(base);
      const ma=mul(mul(f,a),ei),mv=mul(mul(f,v),ei);
      const ra=mul(baseInv,ma),rv=mul(baseInv,mv);
      assert(eq(ra,mul(mul(e,a),ei))&&eq(rv,mul(mul(e,v),ei)),"normalize");correctness+=2;
      const cdim=commdim([ra,rv]);assert(cdim===expected,"commutant");encodedDims.push(cdim);checked++;
      const h=add(add(mul(ra,ra),ra),I(n)),proj=mul(h,h);
      const expectedProj=mul(mul(e,direct([...Array(m1).fill(I(2)),...Array(m2).fill(zero)])),ei);
      assert(eq(proj,expectedProj)&&eq(mul(proj,proj),proj)&&eq(mul(proj,rv),mul(rv,proj)),"central projector");
      const r=rank(proj);assert(r===2*m1,"projector rank");centralChecks++;projectorRanks.push(r);
      schmidtRanks.push(schmidt(e,b));
    }
    cases.push({counts,width:n,commutantDimension:expected,encodedDims,operatorSchmidtRanks:schmidtRanks,projectorRanks});
  }
  return {field:2,seed:"0x937e52a1",maskSampler:"deterministic elementary row additions; not uniform",checked,correctness,centralChecks,cases};
}
console.log(JSON.stringify(run(),null,2));
