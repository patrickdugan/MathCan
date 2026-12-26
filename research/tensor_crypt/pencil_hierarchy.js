// Synthetic F2 matrix pencil rank hierarchy, no real keys.
function run(){
  const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
  const add=(a,b)=>a.map((r,i)=>r.map((x,j)=>x^b[i][j]));
  const mul=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,k)=>s^(x&b[k][j]),0)));
  const rank=a=>{const t=a.map(r=>r.slice());let k=0;for(let j=0;j<t[0].length&&k<t.length;j++){let r=k;while(r<t.length&&!t[r][j])r++;if(r===t.length)continue;[t[r],t[k]]=[t[k],t[r]];for(let i=k+1;i<t.length;i++)if(t[i][j])t[i]=t[i].map((x,c)=>x^t[k][c]);k++}return k};
  const inv=a=>{const n=a.length,t=a.map((r,i)=>r.concat(I(n)[i]));for(let j=0;j<n;j++){let r=j;while(r<n&&!t[r][j])r++;if(r===n)return null;[t[r],t[j]]=[t[j],t[r]];for(let i=0;i<n;i++)if(i!==j&&t[i][j])t[i]=t[i].map((x,c)=>x^t[j][c])}return t.map(r=>r.slice(n))};
  const make=parts=>{
    const n=2*parts.reduce((a,b)=>a+b,0),a=I(n).map(r=>r.map(()=>0));let p=0;
    for(const k of parts){for(let i=0;i<k;i++){const j=p+2*i;a[j][j+1]=a[j+1][j]=a[j+1][j+1]=1;if(i+1<k){a[j][j+2]=1;a[j+1][j+3]=1}}p+=2*k}return a;
  };
  const profile=(a,max)=>{const n=a.length,f=add(add(mul(a,a),a),I(n));let p=I(n);return Array.from({length:max},()=>{p=mul(p,f);return rank(p)})};
  const check=(x,y)=>{if(JSON.stringify(x)!==JSON.stringify(y))throw Error("profile mismatch")};
  const cases=[];let rankChecks=0,mobiusChecks=0;
  for(const k of [1,2,3,4,6]){
    const partsA=[k,k+2],partsB=[k+1,k+1],a=make(partsA),b=make(partsB),n=a.length,max=k+2;
    const profiles=[];
    for(const [x,parts] of [[a,partsA],[b,partsB]]){
      check([rank(I(n)),rank(x),rank(add(x,I(n)))],[n,n,n]);rankChecks+=3;
      const expected=Array.from({length:max},(_,i)=>2*parts.reduce((s,v)=>s+Math.max(v-i-1,0),0));
      check(profile(x,max),expected);rankChecks+=max;
      const transforms=[x,add(x,I(n)),inv(x),inv(add(x,I(n))),add(inv(x),I(n)),add(inv(add(x,I(n))),I(n))];
      for(const y of transforms){check(profile(y,max),expected);mobiusChecks+=max}
      profiles.push(expected);
    }
    check(profiles[0].slice(0,k),profiles[1].slice(0,k));
    if(profiles[0][k]===profiles[1][k])throw Error("no distinction");
    cases.push({k,shape:[2,n,n],partsA,partsB,profiles,firstDistinctPower:k+1});
  }
  return {field:2,rankChecks,mobiusChecks,cases};
}
console.log(JSON.stringify(run(),null,2));
