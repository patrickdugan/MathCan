// TENSOR-CRYPT-01B. Synthetic reversible padding and pencil-rank checks.
// Run: node padding_control.js
function test(){
  const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
  const zero=n=>Array.from({length:n},()=>Array(n).fill(0));
  const mod=(a,q)=>(a%q+q)%q;
  const mul=(a,b,q)=>a.map(r=>b[0].map((_,j)=>mod(r.reduce((s,x,k)=>s+x*b[k][j],0),q)));
  const sub=(a,b,q)=>a.map((r,i)=>r.map((x,j)=>mod(x-b[i][j],q)));
  const neg=(a,q)=>a.map(r=>r.map(x=>mod(-x,q)));
  const block=(a,b,c,d)=>a.map((r,i)=>r.concat(b[i])).concat(c.map((r,i)=>r.concat(d[i])));
  const lift=a=>block(a,I(a.length),I(a.length),zero(a.length));
  const inverse=(a,q)=>block(zero(a.length),I(a.length),I(a.length),neg(a,q));
  const rank=(a,q)=>{
    const t=a.map(r=>r.slice());let k=0;
    for(let j=0;j<t[0].length&&k<t.length;j++){
      let r=k;while(r<t.length&&t[r][j]===0)r++;if(r===t.length)continue;
      [t[r],t[k]]=[t[k],t[r]];
      for(let i=k+1;i<t.length;i++){const u=t[k][j],v=t[i][j];t[i]=t[i].map((x,c)=>mod(u*x-v*t[k][c],q))}
      k++;
    }return k;
  };
  const matrices=q=>Array.from({length:q**4},(_,i)=>{
    let a=[];for(let j=0;j<4;j++){a.push(i%q);i=Math.floor(i/q)}return [a.slice(0,2),a.slice(2)];
  });
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  let inverseChecks=0,pencilChecks=0,maskChecks=0;
  for(const q of [2,3]){
    const ms=matrices(q);
    for(const a of ms){
      const v=lift(a);if(!eq(mul(v,inverse(a,q),q),I(4))||!eq(mul(inverse(a,q),v,q),I(4)))throw Error("inverse");
      inverseChecks++;
      for(const b of ms){
        const delta=sub(v,lift(b),q);
        if(rank(delta,q)!==rank(sub(a,b,q),q))throw Error("pencil");pencilChecks++;
        const left=lift(b),right=inverse(a,q);
        if(rank(mul(mul(left,delta,q),right,q),q)!==rank(delta,q))throw Error("masked pencil");maskChecks++;
      }
    }
  }
  return {fields:[2,3],dimensions:[2,4],inverseChecks,pencilChecks,maskChecks};
}
console.log(JSON.stringify(test(),null,2));
