// Exact F2 toy tensor orbit and Boolean polynomial certificates.
// Run: node tensor_local.js
function run(){
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
  const mul=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,k)=>s^(x&b[k][j]),0)));
  const add=(a,b)=>a.map((r,i)=>r.map((x,j)=>x^b[i][j]));
  const rank=a=>{const t=a.map(r=>r.slice());let k=0;for(let j=0;j<t[0].length&&k<t.length;j++){let r=k;while(r<t.length&&!t[r][j])r++;if(r===t.length)continue;[t[r],t[k]]=[t[k],t[r]];for(let i=k+1;i<t.length;i++)if(t[i][j])t[i]=t[i].map((x,c)=>x^t[k][c]);k++}return k};
  const inv=a=>{const n=a.length,t=a.map((r,i)=>r.concat(I(n)[i]));for(let j=0;j<n;j++){let r=j;while(r<n&&!t[r][j])r++;if(r===n)return null;[t[r],t[j]]=[t[j],t[r]];for(let i=0;i<n;i++)if(i!==j&&t[i][j])t[i]=t[i].map((x,c)=>x^t[j][c])}return t.map(r=>r.slice(n))};
  const fromBits=(x,n)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>(x>>(i*n+j))&1));
  const gl2=Array.from({length:16},(_,x)=>fromBits(x,2)).filter(a=>inv(a));
  const slices=(x,n)=>[fromBits(x,n),fromBits(x>>(n*n),n)];
  const encode=s=>s.flat(2).reduce((v,b,i)=>v|(b<<i),0);
  const mask=(s,u,v,w)=>u.map(r=>mul(mul(v,r.reduce((t,b,i)=>b?add(t,s[i]):t,s[0].map(row=>row.map(()=>0)))),w));
  const flatten=(x,axis)=>Array.from({length:2},(_,i)=>Array.from({length:4},(_,j)=>{let coord=[];let k=0;for(let a=0;a<3;a++)coord.push(a===axis?i:(j>>(k++))&1);return (x>>(coord[0]*4+coord[1]*2+coord[2]))&1}));
  const flat=x=>[0,1,2].map(a=>rank(flatten(x,a)));
  const pencil=s=>[rank(s[0]),rank(s[1]),rank(add(s[0],s[1]))].sort((a,b)=>a-b).join(",");
  const orbit=x=>{const o=new Map();for(const u of gl2)for(const v of gl2)for(const w of gl2){const y=encode(mask(slices(x,2),u,v,w));o.set(y,(o.get(y)||0)+1)}return o};
  const g=(1<<0)|(1<<7),h=(1<<1)|(1<<2)|(1<<4),og=orbit(g),oh=orbit(h);
  let flattened=0,pencilChecks=0;
  for(const [o,expected] of [[og,"1,1,2"],[oh,"1,2,2"]])for(const x of o.keys()){
    assert(flat(x).join(",")==="2,2,2","flatten");flattened++;
    assert(pencil(slices(x,2))===expected,"pencil");pencilChecks++;
  }
  assert([...og.keys()].every(x=>!oh.has(x)),"orbit overlap");
  const rankOne=[];for(let a=1;a<4;a++)for(let b=1;b<4;b++)for(let c=1;c<4;c++){
    let x=0;for(let i=0;i<2;i++)for(let j=0;j<2;j++)for(let k=0;k<2;k++)if(((a>>i)&1)&&((b>>j)&1)&&((c>>k)&1))x|=1<<(4*i+2*j+k);
    rankOne.push(x);
  }
  const ranks=new Map([[0,0]]);let frontier=[0];for(let d=1;frontier.length;d++){const next=[];for(const x of frontier)for(const y of rankOne)if(!ranks.has(x^y)){ranks.set(x^y,d);next.push(x^y)}frontier=next}
  assert(ranks.size===256&&ranks.get(g)===2&&ranks.get(h)===3,"tensor ranks");
  let allOrbitChecks=0;const unseen=new Set(Array.from({length:256},(_,i)=>i)),classes=[];
  while(unseen.size){const x=unseen.values().next().value,o=orbit(x);for(const y of o.keys()){assert(unseen.has(y),"partition");unseen.delete(y);assert(ranks.get(y)===ranks.get(x),"rank orbit");allOrbitChecks++}classes.push({representative:x,size:o.size,tensorRank:ranks.get(x),flatteningRanks:flat(x),pencilRanks:pencil(slices(x,2))})}
  const pts=[...og.keys(),...oh.keys()],ng=og.size;
  const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
  const pop=x=>{let p=0;while(x){p++;x&=x-1}return p};
  // Solve f=0 on G orbit, f=1 on H orbit, for Boolean polynomials over F_2.
  // Carry exact dual witnesses (row combinations) through elimination.
  const solve=d=>{
    const mons=Array.from({length:256},(_,i)=>i).filter(i=>pop(i)<=d);
    const basis=new Map();let dual=null;
    for(let i=0;i<pts.length;i++){
      const x=pts[i];let row=0n;for(let j=0;j<mons.length;j++)if((x&mons[j])===mons[j])row|=1n<<BigInt(j);
      let rhs=+(i>=ng),witness=1n<<BigInt(i);
      while(row){const p=row.toString(2).length-1;if(!basis.has(p)){basis.set(p,{row,rhs,witness});break}const b=basis.get(p);row^=b.row;rhs^=b.rhs;witness^=b.witness}
      if(!row&&rhs){dual=pts.filter((_,j)=>(witness>>BigInt(j))&1n);break}
    }
    if(dual){
      assert(mons.every(m=>dual.reduce((p,x)=>p^+((x&m)===m),0)===0),"dual monomial");
      assert(dual.reduce((p,x)=>p^+(oh.has(x)),0)===1,"dual labels");
      return {degree:d,monomials:mons.length,possible:false,dualPoints:dual};
    }
    let coeff=0n;for(const p of [...basis.keys()].sort((a,b)=>a-b)){const b=basis.get(p);let v=b.rhs;let r=b.row&coeff;while(r){v^=1;r&=r-1n}if(v)coeff|=1n<<BigInt(p)}
    const support=mons.filter((_,j)=>(coeff>>BigInt(j))&1n);
    assert(pts.every((x,i)=>support.reduce((p,m)=>p^+((x&m)===m),0)===+(i>=ng)),"primal");
    return {degree:d,monomials:mons.length,possible:true,polynomialSupport:support};
  };
  const degreeResults=[];for(let d=0;d<=8;d++){const r=solve(d);degreeResults.push(r);if(r.possible)break}
  // Second control: two 2x4x4 pencils with identical ranks for every coefficient.
  const c=[[0,1],[1,1]],z=[[0,0],[0,0]],i2=I(2);
  const block=(a,b,c,d)=>a.map((r,i)=>r.concat(b[i])).concat(c.map((r,i)=>r.concat(d[i])));
  const p=block(c,z,z,c),j=block(c,i2,z,c);
  const sA=[I(4),p],sB=[I(4),j];
  const defect=s=>{const r=mul(inv(s[0]),s[1]);return rank(add(add(mul(r,r),r),I(4)))};
  assert(pencil(sA)==="4,4,4"&&pencil(sB)==="4,4,4","matched pencil");
  assert(defect(sA)===0&&defect(sB)===2,"defect");
  let rng=1234567;const next=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng>>>31};
  const gl4=()=>{while(true){const a=Array.from({length:4},()=>Array.from({length:4},next));if(inv(a))return a}};
  let matchedPencilChecks=0,defectChecks=0;
  for(const u of gl2)for(let k=0;k<32;k++){const v=gl4(),w=gl4();for(const [s,target] of [[sA,0],[sB,2]]){const t=mask(s,u,v,w);assert(pencil(t)==="4,4,4","mask pencil");matchedPencilChecks++;assert(defect(t)===target,"mask defect");defectChecks++}}
  return {field:2,localGroupSize:216,rankOneCount:rankOne.length,orbitSizes:[og.size,oh.size],orbitMultiplicities:[...new Set([...og.values()])].concat([...new Set([...oh.values()])]),flattened,pencilChecks,allOrbitChecks,classes,degreeResults,matchedPencilChecks,defectChecks,matchedPencilRankProfile:[4,4,4],defectRanks:[0,2]};
}
console.log(JSON.stringify(run(),null,2));
