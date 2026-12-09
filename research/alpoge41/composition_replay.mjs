// Deterministic independent bounded reference replay.
function replay() {
  function insist(b,s){if(!b)throw Error(s)}
  function checkCover(a,z,rs){
    for(const [lo,hi] of rs){if(lo!==a||a>=hi||hi>z)return false;a=hi}return a===z
  }
  function checkProd(S,l,u,x,y,L,U){return S>0n&&L*S<=l*x&&u*y<=U*S}
  function rounded(S,l,u,x,y){return [l*x/S,(u*y+S-1n)/S]}
  function gen(S,b,B,k){
    let l=b*S/B,u=(b*S+B-1n)/B,L=S,U=S;const trace=[];
    for(const v of k.toString(2)){
      const bit=v==="1",[a,z]=rounded(S,L,U,L,U);
      [L,U]=bit?rounded(S,a,z,l,u):[a,z];
      trace.push({bit,a,z,L,U})
    }
    return {l,u,L,U,trace}
  }
  function check(S,b,B,k,c){
    if(!(S>0n&&b>0n&&b<=B&&c.l*B<=S*b&&S*b<=c.u*B))return false;
    let exp=0n,L=S,U=S;
    for(const p of c.trace){
      if(!checkProd(S,L,U,L,U,p.a,p.z))return false;
      if(p.bit){if(!checkProd(S,p.a,p.z,c.l,c.u,p.L,p.U))return false}
      else if(p.L!==p.a||p.U!==p.z)return false;
      exp=2n*exp+(p.bit?1n:0n);L=p.L;U=p.U
    }
    return exp===k&&L===c.L&&U===c.U
  }
  const counts={cover_candidates:0,cover_accepted:0,cover_point_checks:0,power_cases:0,power_steps:0,mutations_rejected:0,huge_endpoint_cases:0,huge_steps:0};
  const all=[];for(let a=0;a<=4;a++)for(let z=0;z<=4;z++)all.push([a,z]);
  function coverTest(rs){
    for(let a=0;a<=4;a++)for(let z=a;z<=4;z++){
      const ok=checkCover(a,z,rs);counts.cover_candidates++;
      // Independent direct specification: nonempty, ordered runs within bounds,
      // and exactly one membership for each point.
      const ordered=rs.every(([l,r],i)=>l<r&&l>=a&&r<=z&&(!i||rs[i-1][1]<=l));
      const full=Array.from({length:z-a},(_,i)=>a+i).every(k=>rs.filter(([l,r])=>l<=k&&k<r).length===1);
      insist(ok===(ordered&&full),"coverage mismatch");
      if(ok){counts.cover_accepted++;counts.cover_point_checks+=z-a}
    }
  }
  coverTest([]);for(const a of all){coverTest([a]);for(const b of all){coverTest([a,b]);for(const c of all)coverTest([a,b,c])}}
  for(let B=1n;B<=8n;B++)for(let b=1n;b<=B;b++)for(let k=0n;k<=32n;k++)for(const bits of [1n,3n,8n,16n]){
    const S=1n<<bits,c=gen(S,b,B,k);
    insist(check(S,b,B,k,c),"valid power rejected");
    insist(c.L*B**k<=S*b**k&&S*b**k<=c.U*B**k,"exact enclosure mismatch");
    counts.power_cases++;counts.power_steps+=c.trace.length;
    for(const bad of [
      [k+1n,c],
      [k,{...c,L:c.L+1n}],
      [k,{...c,l:c.u+1n}],
      [k,{...c,trace:[{...c.trace[0],a:c.trace[0].a+1n},...c.trace.slice(1)]}]
    ]){insist(!check(S,b,B,bad[0],bad[1]),"bad certificate accepted");counts.mutations_rejected++}
  }
  const crossings=[[20,"726818"],[40,"762123384787"],[80,"837963523372001241319909"],[160,"1013035739299659071135698605846798551586536899367"],[512,"9293584264128987901384440660653081117630633404975079641076009770578364573633075645167623918067512986930843040596952636663673675798576024949780480621393958"]];
  let maxSteps=0;
  for(const [i,ns] of crossings){
    const b=1n<<BigInt(i),B=b+1n,S=1n<<2048n,n=BigInt(ns);
    for(const k of [n-1n,n]){
      const c=gen(S,b,B,k);insist(check(S,b,B,k,c),"huge certificate rejected");
      insist(k<n?2n*c.L>S:2n*c.U<S,"crossing sign uncertified");
      counts.huge_endpoint_cases++;counts.huge_steps+=c.trace.length;maxSteps=Math.max(maxSteps,c.trace.length)
    }
  }
  return {schema:"alpoge41-composition-replay-v1",counts,max_huge_trace_steps:maxSteps,scope:"independent JS reference tests of half-open cover and MSB-first power predicates; not Lean execution"};
}
console.log(JSON.stringify(replay(),null,2));
