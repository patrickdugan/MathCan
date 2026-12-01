// TENSOR-CRYPT-01: finite exact verifier, synthetic toy programs only.
// Run: node verify.js
function run(){
  "use strict";
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const mod=(a,q)=>((a%q)+q)%q;
  const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
  const mul=(a,b,q)=>a.map(row=>b[0].map((_,j)=>mod(row.reduce((s,x,k)=>s+x*b[k][j],0),q)));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const inv=(a,q)=>{
    const n=a.length,t=a.map((r,i)=>r.concat(I(n)[i]));
    for(let j=0;j<n;j++){
      let r=j;while(r<n&&t[r][j]===0)r++;if(r===n)return null;
      [t[r],t[j]]=[t[j],t[r]];
      let u=1;while(mod(u*t[j][j],q)!==1)u++;
      t[j]=t[j].map(x=>mod(x*u,q));
      for(let i=0;i<n;i++)if(i!==j){let v=t[i][j];t[i]=t[i].map((x,k)=>mod(x-v*t[j][k],q))}
    }
    return t.map(r=>r.slice(n));
  };
  const rank=(a,q)=>{
    const t=a.map(r=>r.slice());let k=0;
    for(let j=0;j<t[0].length&&k<t.length;j++){
      let r=k;while(r<t.length&&t[r][j]===0)r++;if(r===t.length)continue;
      [t[r],t[k]]=[t[k],t[r]];
      for(let i=k+1;i<t.length;i++){const u=t[k][j],v=t[i][j];t[i]=t[i].map((x,c)=>mod(u*x-v*t[k][c],q))}
      k++;
    }
    return k;
  };
  let state=0x1badf00d;
  const rand=q=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*q)};
  const matrix=(n,q)=>Array.from({length:n},()=>Array.from({length:n},()=>rand(q)));
  const gl=(n,q)=>{while(true){const a=matrix(n,q);if(inv(a,q))return a}};
  const product=(a,word,q)=>a.reduce((p,row,i)=>mul(row[word[i]],p,q),I(a[0][0].length));
  const mask=(a,s,q)=>a.map((row,i)=>row.map(b=>mul(mul(s[i+1],b,q),inv(s[i],q),q)));
  const simulate=(shape,n,q,oracle)=>{
    const L=shape.length,base=Array(L).fill(0);let calls=0;
    const recover=word=>{
      const cols=I(n).map((v)=>{calls++;return oracle(word,v)});
      return Array.from({length:n},(_,i)=>cols.map(c=>c[i]));
    };
    const t=recover(base),ti=inv(t,q);assert(ti,"reference output singular");
    const c=shape.map((k,i)=>Array.from({length:k},(_,b)=>{
      let v=t;if(b){let w=base.slice();w[i]=b;v=recover(w)}
      return i===L-1?v:mul(ti,v,q);
    }));
    return {c,calls};
  };
  const words=function*(shape,p=[]){if(p.length===shape.length){yield p;return}for(let i=0;i<shape[p.length];i++)yield* words(shape,p.concat(i))};
  const oracle=(a,q)=>(w,v)=>mul(product(a,w,q),v.map(x=>[x]),q).map(r=>r[0]);
  let programs=0,pathChecks=0,queries=0,gaugeChecks=0,branchRankChecks=0;
  for(const q of [2,3,5,7])for(let t=0;t<16;t++){
    const n=2+t%3,L=2+t%4,shape=Array.from({length:L},(_,i)=>2+(t+i)%2);
    const a=shape.map(k=>Array.from({length:k},(_,j)=>j?matrix(n,q):gl(n,q)));
    const {c,calls}=simulate(shape,n,q,oracle(a,q));queries+=calls;
    assert(calls===n*(1+shape.reduce((s,k)=>s+k-1,0)),"oracle count");
    const s=[I(n),...Array.from({length:L-1},()=>gl(n,q)),I(n)];
    const b=mask(a,s,q);let p=I(n);
    const r=[I(n)];for(let i=0;i<L-1;i++){p=mul(a[i][0],p,q);r.push(mul(s[i+1],p,q))}
    r.push(I(n));
    assert(eq(b,mask(c,r,q)),"gauge identity");gaugeChecks++;
    for(const w of words(shape)){const target=product(a,w,q);assert(eq(target,product(c,w,q))&&eq(target,product(b,w,q)),"path");pathChecks++}
    for(let i=0;i<L;i++)for(let j=0;j<shape[i];j++){assert(rank(b[i][j],q)===rank(a[i][j],q),"rank");branchRankChecks++}
    programs++;
  }
  const group=[];
  for(let bits=0;bits<16;bits++){const a=[[bits&1,(bits>>1)&1],[(bits>>2)&1,(bits>>3)&1]];if(inv(a,2))group.push(a)}
  const a=[[[[1,1],[0,1]],[[0,0],[0,1]]],[[[0,1],[1,0]],[[1,1],[1,1]]],[[[1,0],[1,1]],I(2)]];
  const c=simulate([2,2,2],2,2,oracle(a,2)).c;
  const da=new Map(),dc=new Map();
  const inc=(m,x)=>{let k=JSON.stringify(x);m.set(k,(m.get(k)||0)+1)};
  let exactDraws=0;
  for(const s of group)for(const t of group){inc(da,mask(a,[I(2),s,t,I(2)],2));inc(dc,mask(c,[I(2),s,t,I(2)],2));exactDraws++}
  assert(da.size===dc.size&&[...da].every(([k,v])=>dc.get(k)===v),"exact distribution mismatch");
  const rankOne=[[1,0],[0,0]],zero=[[0,0],[0,0]],id=I(2);
  const projA=[[id,rankOne],[id,id]],projB=[[id,id],[id,id]];
  let projectedChecks=0,projectedDistinguishes=0;
  for(const w of words([2,2]))for(const v of [[0,0],[0,1],[1,0],[1,1]]){
    assert(oracle(projA,2)(w,v)[0]===oracle(projB,2)(w,v)[0],"projected oracle");projectedChecks++;
  }
  for(const s of group){
    assert(rank(mask(projA,[id,s,id],2)[0][1],2)===1&&rank(mask(projB,[id,s,id],2)[0][1],2)===2,"projected leak");projectedDistinguishes++;
  }
  const singA=[[rankOne,rankOne],[zero,zero]],singB=[[id,id],[zero,zero]];
  let singularChecks=0,singularDistinguishes=0;
  for(const w of words([2,2]))for(const v of [[0,0],[0,1],[1,0],[1,1]]){
    assert(eq(oracle(singA,2)(w,v),oracle(singB,2)(w,v)),"singular oracle");singularChecks++;
  }
  for(const s of group){assert(rank(mask(singA,[id,s,id],2)[0][0],2)===1&&rank(mask(singB,[id,s,id],2)[0][0],2)===2,"singular leak");singularDistinguishes++}
  return {seed:"0x1badf00d",fields:[2,3,5,7],programs,pathChecks,queries,gaugeChecks,branchRankChecks,exactGL2GroupSize:group.length,exactDrawsPerDistribution:exactDraws,exactDistinctTranscripts:da.size,exactDistributionEqual:true,projectedChecks,projectedDistinguishes,singularChecks,singularDistinguishes};
}
console.log(JSON.stringify(run(),null,2));
