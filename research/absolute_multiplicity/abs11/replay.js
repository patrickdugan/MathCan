// ABS-11: exact finite second-moment and corrected determinant controls.
function main(){
  const check=(x,msg)=>{if(!x)throw Error(msg)};
  const abs=x=>x<0n?-x:x;
  const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
  const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
  const dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0n);
  const norm=x=>dot(x,x);
  const prim=x=>{const g=x.reduce((s,v)=>gcd(s,v),0n);return g?x.map(v=>v/g):x};
  function rank(rows,n){
    const A=rows.map(x=>x.slice());let k=0;
    for(let j=0;j<n&&k<A.length;j++){
      let t=k;while(t<A.length&&!A[t][j])t++;if(t===A.length)continue;
      [A[k],A[t]]=[A[t],A[k]];
      for(let i=k+1;i<A.length;i++)if(A[i][j]){const a=A[k][j],b=A[i][j];A[i]=prim(A[i].map((v,z)=>a*v-b*A[k][z]))}
      k++;
    }
    return k;
  }
  function frame(rows,n,name){
    const m=rows.length,T=rows.reduce((s,x)=>s+norm(x),0n);
    const S=rows.reduce((s,x)=>s+rows.reduce((t,y)=>t+dot(x,y)**2n,0n),0n);
    const nn=BigInt(n),etaN=nn*S-T*T;check(etaN>=0n,"nonnegative variance");
    const st={dimension:n,name,rows:m,trace:String(T),trace_square:String(S),eta_numerator:String(etaN),eta_denominator:String(T*T),full_rank:rank(rows,n),tests:0,rank_moment_equal:0,injectivity_only_failures:0,worst_lost_dimension:0};
    const masks=new Set();
    if(m<=12){for(let i=0;i<(1<<m);i++)masks.add(BigInt(i))}
    else{
      for(let j=0;j<=m;j++)masks.add((1n<<BigInt(j))-1n);
      for(let j=0;j<m;j++)masks.add(1n<<BigInt(j));
      let state=0x4ac3f8d1n;
      for(let k=0;k<128;k++){let mask=0n;for(let j=0;j<m;j++){state=(1664525n*state+1013904223n)&0xffffffffn;if((state>>24n)%8n<BigInt(k%8))mask|=1n<<BigInt(j)}masks.add(mask)}
    }
    for(const mask of masks){
      let keep=[],D=0n;
      rows.forEach((x,j)=>{if(mask&(1n<<BigInt(j)))D+=norm(x);else keep.push(x)});
      const R=BigInt(rank(keep,n)),K=T-D;
      const SK=keep.reduce((s,x)=>s+keep.reduce((t,y)=>t+dot(x,y)**2n,0n),0n);
      check(SK<=S&&R*SK>=K*K&&R*S>=K*K,"rank-moment certificate");
      check((nn-R)*T*T<=nn*(2n*D*T+etaN),"normalized defect bound");
      st.tests++;
      st.rank_moment_equal+=Number(R*S===K*K);
      st.injectivity_only_failures+=Number(st.full_rank===n&&(nn-R)*T>nn*D);
      st.worst_lost_dimension=Math.max(st.worst_lost_dimension,n-Number(R));
    }
    return st;
  }
  const frames=[];
  for(const n of [2,4,8,16]){
    const E=arr(n,i=>arr(n,j=>i===j?1n:0n));
    let H=[[1n]];while(H.length<n)H=[...H.map(r=>[...r,...r]),...H.map(r=>[...r,...r.map(x=>-x)])];
    frames.push(frame([...E,...E],n,"coordinate_tight"));
    frames.push(frame([...E,...arr(3*n,()=>E[0])],n,"coordinate_skew"));
    frames.push(frame([...H,...H],n,"hadamard_tight"));
    frames.push(frame([...H,...arr(n,()=>H[0])],n,"hadamard_skew"));
    frames.push(frame(arr(n,()=>E[0]),n,"rank_deficient"));
    if(n===4||n===16){const r=BigInt(Math.sqrt(n));frames.push(frame([...E.map(v=>v.map(x=>r*x)),...H],n,"mixed_tight"))}
  }
  function Q(a,b=1n){check(b!==0n,"nonzero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
  const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
  const sub=(x,y)=>add(x,[-y[0],y[1]]);
  const mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]);
  const div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]);
  const le=(x,y)=>x[0]*y[1]<=y[0]*x[1];
  const pow=(p,k)=>k>=0?Q(p**BigInt(k)):Q(1n,p**BigInt(-k));
  const dp=(x,y)=>x.reduce((s,v,i)=>add(s,mul(v,y[i])),Q(0n));
  const gram=A=>[dp(A[0],A[0]),dp(A[0],A[1]),dp(A[1],A[1])];
  const gd=([u,v,w])=>sub(mul(u,w),mul(v,v));
  function vi(x,p){let [a,b]=x;check(a!==0n,"valuation nonzero");a=abs(a);let k=0;while(a%p===0n){a/=p;k++}while(b%p===0n){b/=p;k--}return k}
  const intAt=(x,p)=>x[0]===0n||vi(x,p)>=0;
  const clear=(r,p)=>Math.max(0,...r.map(x=>x[0]===0n?0:-vi(x,p)));
  const primes=[2n,3n,5n,7n];
  const st={fixtures:0,local_checks:0,exact_budget_equal:0,twist_volume_nontrivial:0,nontrivial_index:0,nontrivial_completion:0,mutants:{index:0,completion_denominator:0,twist_volume:0,completion_norm:0,independence:0}};
  function budget(T,twists){
    const G0=gram(T),D0=gd(G0);check(D0[0]>0n,"independence");
    let C=1n,A=1n,R=1n;
    for(let i=0;i<primes.length;i++){
      const p=primes[i],ts=twists[i],U=T.map(row=>row.map((v,j)=>mul(v,pow(p,ts[j])))),G=gram(U),D=gd(G);
      const e=clear(U[0],p),g=clear(U[1],p),rat=div(D0,D),l=Math.max(0,-vi(rat,p));
      const V=U.map((row,j)=>row.map(v=>mul(v,pow(p,j===0?e:g))));
      check(V.flat().every(v=>intAt(v,p)),"local carrier");
      check(gram(V).every(v=>intAt(v,p)),"integral Gram");
      check(vi(D0,p)>=-2*e-2*g-l,"local corrected determinant");
      check(vi(D,p)===vi(D0,p)+2*(ts[0]+ts[1]),"twist determinant");
      C*=p**BigInt(e);A*=p**BigInt(g);R*=p**BigInt(l);st.local_checks++;
    }
    const K=C*C*A*A*R,integral=mul(D0,Q(K));
    check(integral[1]===1n&&integral[0]>=1n,"product formula");
    const B=G0[2];
    const upper=mul(mul(G0[0],B),Q(K));
    check(le(Q(1n),upper),"corrected upper bound");
    st.fixtures++;st.exact_budget_equal+=Number(integral[0]===1n);
    st.twist_volume_nontrivial+=Number(R>1n);st.nontrivial_index+=Number(C>1n);st.nontrivial_completion+=Number(A>1n);
    return {C,A,R,D0,B,upper,u:G0[0]};
  }
  for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++){
    if(a*d===b*c)continue;
    for(let t=0;t<4;t++){
      const D1=2n**BigInt(t+1)*3n**BigInt((a+2)%3);
      const D2=5n**BigInt((d+2)%3)*7n**BigInt((b+2+t)%3);
      const T=[[Q(BigInt(a),D1),Q(BigInt(b),D1)],[Q(BigInt(c),D2),Q(BigInt(d),D2)]];
      budget(T,primes.map((_,i)=>[(a+2+t+i)%3-1,(d+2+2*t+i)%3-1]));
    }
  }
  const zero=()=>primes.map(()=>[0,0]);
  for(let j=1;j<=12;j++){
    const p=2n**BigInt(j);
    let b=budget([[Q(1n,p),Q(0n)],[Q(0n),Q(1n)]],zero());
    check(!le(Q(1n),div(b.upper,Q(b.C*b.C))),"index omission");st.mutants.index++;
    b=budget([[Q(1n),Q(0n)],[Q(0n),Q(1n,p)]],zero());
    check(!le(Q(1n),div(b.upper,Q(b.A*b.A))),"completion denominator omission");st.mutants.completion_denominator++;
    let tw=zero();tw[0]=[j,0];
    b=budget([[Q(1n,p),Q(0n)],[Q(0n),Q(1n)]],tw);
    check(!le(Q(1n),div(b.upper,Q(b.R))),"twist volume omission");st.mutants.twist_volume++;
    tw=zero();tw[0]=[j,-j];
    b=budget([[Q(1n,p),Q(0n)],[Q(0n),Q(p)]],tw);
    check(!le(Q(1n),div(b.upper,b.B)),"completion norm omission");st.mutants.completion_norm++;
    check(gd(gram([[Q(p),Q(1n)],[Q(p),Q(1n)]]))[0]===0n,"rank collapse");
    st.mutants.independence++;
  }
  return {frame_families:frames.length,frame_deletions:frames.reduce((s,x)=>s+x.tests,0),injectivity_only_failures:frames.reduce((s,x)=>s+x.injectivity_only_failures,0),frames,determinant:st};
}
console.log(JSON.stringify(main()));
