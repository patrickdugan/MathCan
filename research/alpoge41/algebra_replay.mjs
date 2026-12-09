// Deterministic independent arithmetic replay.
function replay(){
  function assert(x,msg){if(!x)throw Error(msg)}
  const counts={conversion_cases:0,conversion_values:0,scaled_difference_cases:0,scaled_difference_values:0,selected_drops:0,other_length_preserved:0,lane_cases:0,lane_values:0,bernoulli_cases:0,admitted_blocks:0,block_remainder_checks:0,envelope_checks:0,explicit_negative_controls:0};
  const range=(a,b)=>Array.from({length:b-a+1},(_,i)=>a+i);
  function* tuples(xs,d){if(!d){yield [];return}for(const x of xs)for(const t of tuples(xs,d-1))yield [x,...t]}
  function horner(p,n){let s=0n;for(let i=p.length-1;i>=0;i--)s=s*n+p[i];return s}
  function choose(n,j){let c=1n;for(let i=1n;i<=BigInt(j);i++){if(i>n)return 0n;c=c*(n-i+1n)/i}return c}
  function newton(p){let row=p.map((_,i)=>horner(p,BigInt(i))),out=[];while(row.length){out.push(row[0]);row=row.slice(1).map((x,i)=>x-row[i])}return out}
  function evalN(cs,n){return cs.reduce((s,c,j)=>s+c*choose(n,j),0n)}
  function step(b,B,cs){return b===B?cs.slice(1).map(c=>b*c):cs.map((c,j)=>(b-B)*c+b*(cs[j+1]??0n))}
  const indices=[0n,1n,2n,3n,5n,8n,16n,10n**40n+37n];
  const polynomials=[[]];
  for(let d=1;d<=4;d++)for(const p of tuples(range(-2,2),d))polynomials.push(p.map(BigInt));
  for(const p of polynomials){
    const cs=newton(p);counts.conversion_cases++;
    for(const n of indices){assert(evalN(cs,n)===horner(p,n),"conversion");counts.conversion_values++}
    for(const b of [-3n,-1n,1n,2n,4n])for(const B of [1n,2n,4n]){
      const q=step(b,B,cs);counts.scaled_difference_cases++;
      if(b===B&&cs.length){assert(q.length+1===cs.length,"selected length");counts.selected_drops++}
      else if(b!==B){assert(q.length===cs.length,"other length");counts.other_length_preserved++}
      for(const n of indices){
        assert(evalN(q,n)===b*horner(p,n+1n)-B*horner(p,n),"scaled difference coefficient identity");
        counts.scaled_difference_values++;
      }
    }
  }
  // Actual signed exponential sums, including duplicate bases and padding.
  for(const p of polynomials.slice(0,31))for(const r of [-2n,1n,3n])for(const s of [1n,3n]){
    const terms=[[r,p],[s,[1n,-2n,0n]]],B=3n;
    const coeff=terms.map(([b,q])=>[b,newton(q)]);
    const child=coeff.map(([b,c])=>[b,step(b,B,c)]);
    const count=xs=>xs.reduce((s,[_,q])=>s+q.length,0);
    assert(count(child)<=count(coeff),"lane length");
    if(coeff.some(([b,c])=>b===B&&c.length))assert(count(child)<count(coeff),"lane strict");
    for(let n=0n;n<=12n;n++){
      const f=k=>terms.reduce((z,[b,q])=>z+horner(q,k)*b**k,0n);
      const g=child.reduce((z,[b,q])=>z+evalN(q,n)*b**n,0n);
      assert(g===f(n+1n)-B*f(n),"lane identity");counts.lane_values++;
    }
    counts.lane_cases++;
  }
  for(let b=0n;b<=12n;b++)for(let g=0n;g<=6n;g++)for(let t=0n;t<=12n;t++){
    const B=b+g;assert(b**t*(b+t*g)<=b*B**t,"Bernoulli");counts.bernoulli_cases++;
    if(b>0n&&b<=t*g){
      assert(2n*b**t<=B**t,"block");counts.admitted_blocks++;
      for(let m=0n;m<=4n;m++)for(let r=0n;r<=3n;r++){
        const k=t*m+r;assert(2n**m*b**k<=B**k,"block remainder");counts.block_remainder_checks++;
        if(k>0n)for(let e=0n;e<=2n;e++){
          const L=2n,S=1n,d=2n;
          if(2n*S*k**e<L*2n**m){
            assert(2n*S*k**(d+e)*b**k<L*k**d*B**k,"envelope");
            counts.envelope_checks++;
          }
        }
      }
    }
  }
  const controls=[2n*3n**2n>4n**2n,
    evalN(step(3n,3n,[5n,7n,11n]),4n)!==evalN([5n,7n,11n],4n),
    evalN([0n,0n,1n],3n)!==horner([0n,0n,1n],3n),
    2n*1n**0n>1n**0n];
  assert(controls.every(Boolean),"negative controls");counts.explicit_negative_controls=controls.length;
  return {schema:"alpoge41-algebra-replay-v1",counts,largest_polynomial_index:indices.at(-1).toString(),scope:"independent BigInt Newton conversion and difference checks; bounded dominance replay, not Lean execution"};
}
console.log(JSON.stringify(replay(),null,2));
