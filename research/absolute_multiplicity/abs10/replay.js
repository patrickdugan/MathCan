// ABS-10: exact coupled-jet replay. Run: node research/absolute_multiplicity/abs10/replay.js
function main(){
  const abs=x=>x<0n?-x:x;
  const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
  const mod=(a,m)=>((a%m)+m)%m;
  const pow=(a,k)=>a**BigInt(k);
  const bits=x=>abs(x).toString(2).length;
  const center=(x,m)=>{x=mod(x,m);return 2n*x>m?x-m:x};
  const inv=(a,m)=>{if(m===1n)return 0n;let x=mod(a,m),y=m,u=1n,v=0n;while(y){const q=x/y;[x,y]=[y,x-q*y];[u,v]=[v,u-q*v]}check(x===1n,"unit");return mod(u,m)};
  const check=(v,msg)=>{if(!v)throw Error(msg)};
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
  const mv=(A,v)=>A.map(r=>dot(r,v));
  const det=A=>{let n=A.length;if(n===0)return 1n;A=A.map(r=>r.slice());let prev=1n,sgn=1n;for(let i=0;i<n-1;i++){if(A[i][i]===0n){let j=i+1;while(j<n&&A[j][i]===0n)j++;if(j===n)return 0n;[A[i],A[j]]=[A[j],A[i]];sgn=-sgn}const p=A[i][i];for(let j=i+1;j<n;j++){for(let k=i+1;k<n;k++){let t=A[j][k]*p-A[j][i]*A[i][k];check(t%prev===0n,"Bareiss");A[j][k]=t/prev}A[j][i]=0n}prev=p}return sgn*A[n-1][n-1]};
  const choose=(n,k)=>{if(k<0||k>n)return 0n;let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v};
  const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
  const eye=(n,j,m=1n)=>arr(n,i=>i===j?m:0n);
  const fact=n=>{let a=[];for(let p=2n;p*p<=n;p++){let e=0;while(n%p===0n){n/=p;e++}if(e)a.push([p,e])}if(n>1n)a.push([n,1]);return a};
  const excess=n=>fact(n).reduce((v,[p,e])=>v*pow(p,e-1),1n);
  const mods=(n,h)=>arr(h,j=>fact(n).reduce((v,[p,e])=>v*pow(p,Math.max(0,h*(e-1)-j*e)),1n));
  const floor=(n,d)=>{check(d>0n,"positive denominator");return (n-mod(n,d))/d};
  const product=a=>a.reduce((x,y)=>x*y,1n);
  const fmt=x=>x.toString();
  const summary=[];
  function geometry(h,m){
    const r=3*h,n=r+m,d=n-1;
    const J=[...arr(h,j=>arr(n,i=>i===j?1n:0n)),...arr(h,j=>arr(n,i=>d-i===j?1n:0n)),...arr(h,j=>arr(n,i=>choose(d-i,j)*((d-i-j)%2===0?1n:-1n)))];
    const cols=[...arr(h,i=>i),...arr(h,i=>d-i),...arr(h,i=>d-h-i)];
    const A=J.map(row=>cols.map(i=>row[i])),D=det(A);
    check(abs(D)===1n,"unimodular lift");
    const B=arr(r,i=>arr(r,j=>((i+j)%2===0?1n:-1n)*det(A.filter((_,k)=>k!==j).map(row=>row.filter((_,k)=>k!==i)))/D));
    for(let i=0;i<r;i++)check(mv(A,B.map(row=>row[i])).every((x,k)=>x===(k===i?1n:0n)),"inverse");
    const lift=v=>{let f=arr(n,()=>0n),u=mv(B,v);cols.forEach((j,i)=>f[j]=u[i]);check(mv(J,f).every((x,i)=>x===v[i]),"lift");return f};
    const K=arr(m,s=>arr(n,i=>choose(h,i-h-s)));
    K.forEach(k=>check(mv(J,k).every(x=>x===0n),"kernel"));
    const H=K.map(x=>K.map(y=>dot(x,y))),G=J.map(x=>J.map(y=>dot(x,y)));
    const gd=det(G);check(gd===det(H)&&gd>0n,"quotient Gram determinant");
    // Exact projection and closest integer representative for m=0,1,2.
    function norm(f){
      let base=dot(f,f);
      if(!m)return {realN:base,realD:1n,Q:base,lossN:0n};
      const kf=K.map(k=>dot(k,f)),den=det(H);
      const z=m===1?[-kf[0]]:[-H[1][1]*kf[0]+H[0][1]*kf[1],H[1][0]*kf[0]-H[0][0]*kf[1]];
      const realN=den*base+dot(z,kf);
      check(realN>=0n,"projection nonnegative");
      const lo=z.map(x=>floor(x,den));
      let Q=null,roundQ=null;
      const cost=zz=>dot(f,f)+2n*dot(zz,kf)+dot(zz,mv(H,zz));
      for(let i=0;i<2;i++)for(let j=0;j<(m===2?2:1);j++){const q=cost(m===1?[lo[0]+BigInt(i)]:[lo[0]+BigInt(i),lo[1]+BigInt(j)]);if(roundQ===null||q<roundQ)roundQ=q}
      check(4n*(den*roundQ-realN)<=BigInt(m)*choose(2*h,h)*den,"rounding expectation bound");
      // For two shifts H has constant diagonal and nonnegative off-diagonal.
      // Its minimum eigenvalue bounds the coefficient displacement. Verify that
      // the incumbent's radius is <3, then enumerate the whole enclosing box.
      const lam=m===1?H[0][0]:H[0][0]-abs(H[0][1]);
      check(lam>0n&&den*roundQ-realN<9n*lam*den,"closest-vector box");
      for(let i=-3;i<=4;i++)for(let j=m===2?-3:0;j<=(m===2?4:0);j++){const q=cost(m===1?[lo[0]+BigInt(i)]:[lo[0]+BigInt(i),lo[1]+BigInt(j)]);if(Q===null||q<Q)Q=q}
      const lossN=den*Q-realN;check(lossN>=0n&&Q<=roundQ,"integer minimum");
      return {realN,realD:den,Q,lossN};
    }
    return {h,m,r,n,d,J,lift,K,gd,norm};
  }
  const triples=[];
  for(let c=2n;c<=32n;c++)for(let a=1n;2n*a<=c;a++)if(gcd(a,c-a)===1n)triples.push([a,c-a,c]);
  for(let h=1;h<=4;h++){
    const geoms=arr(3,m=>geometry(h,m));
    const s={order:h,triples:triples.length,strict:0,cancellation_witnesses:0,max_index_ratio:"1",max_index_ratio_at:null,max_full_eval_bits:0,max_centered_coefficient_bits:0,kernel_basis_checks:0,diagonal_inclusion_checks:0,metric:[]};
    const ms=geoms.map(g=>({extra:g.m,dimension:g.n,gram_det:fmt(g.gd),prescribed_fibers:0,nonintegral_projection:0,max_rounding_loss:"0/1",roundN:0n,roundD:1n,stress_checks:0}));
    for(const [a,b,c] of triples){
      const N=a*b*c,M=excess(a)*excess(b)*excess(c),q=pow(M,h),nh=pow(N,h);
      const local=[a,b,c],unit=[b,a,a],lm=local.map(x=>pow(excess(x),h));
      const charged=local.flatMap(x=>mods(x,h)),I=product(charged);
      check(I%q===0n&&product(lm)===q,"index comparison");
      if(I>q)s.strict++;
      if(I/q>BigInt(s.max_index_ratio)){s.max_index_ratio=fmt(I/q);s.max_index_ratio_at=[a,b,c].map(fmt)}
      let witness=false;
      for(let i=0;i<3;i++){
        const l=lm[i],u=inv(unit[i],l);
        for(let j=0;j<h;j++){
          let v=eye(3*h,i*h+j,j===0?l:1n);
          if(j>0)v[i*h]=center(-pow(local[i]*u,j),l);
          s.max_centered_coefficient_bits=Math.max(s.max_centered_coefficient_bits,bits(v[i*h]));
          check(mod(dot(v.slice(i*h,(i+1)*h),arr(h,k=>pow(local[i]*u,k))),l)===0n,"local kernel");
          witness ||= v.some((x,k)=>x%charged[k]!==0n);
          for(const g of geoms){
            const f=g.lift(v),ev=arr(g.n,k=>pow(a,k)*pow(b,g.d-k));
            check(dot(f,ev)%q===0n,"lifted exact kernel");
            s.kernel_basis_checks++;
          }
          let diag=eye(3*h,i*h+j,charged[i*h+j]);
          for(const g of geoms){const f=g.lift(diag),ev=arr(g.n,k=>pow(a,k)*pow(b,g.d-k));check(dot(f,ev)%q===0n,"charged inclusion");s.diagonal_inclusion_checks++}
        }
      }
      check(witness===(I>q),"strict inclusion witness");
      if(witness)s.cancellation_witnesses++;
      for(let k=0;k<geoms.length;k++){
        const g=geoms[k],st=ms[k];
        const ev=arr(g.n,i=>pow(a,i)*pow(b,g.d-i));
        s.max_full_eval_bits=Math.max(s.max_full_eval_bits,...ev.map(bits));
        const v=arr(g.r,()=>0n);
        for(let i=0;i<3;i++){const l=pow(local[i],h);v[i*h]=center(q*inv(pow(unit[i],g.d),l),l)}
        const f=g.lift(v);check(mod(dot(f,ev),nh)===q,"prescribed residue");
        const nr=g.norm(f);st.prescribed_fibers++;
        if(nr.lossN>0n)st.nonintegral_projection++;
        if(nr.lossN*st.roundD>st.roundN*nr.realD){st.roundN=nr.lossN;st.roundD=nr.realD}
      }
    }
    // Six squarefree-b stress controls; primality and products are verified.
    const ps=[3n,5n,17n,257n,65537n,641n,6700417n];
    for(const p of ps)check(fact(p).length===1&&fact(p)[0][0]===p,"prime");
    for(let j=1;j<=6;j++){
      const c=2n**(2n**BigInt(j)),a=1n,b=c-1n,Z=c/2n,q=pow(Z,h);
      check(product(j<6?ps.slice(0,j):ps)===b,"Fermat product");
      for(let k=0;k<geoms.length;k++){
        const g=geoms[k],st=ms[k],v=arr(g.r,()=>0n);
        v[h]=center(q*inv(1n,pow(b,h)),pow(b,h));v[2*h]=center(q,pow(c,h));
        const f=g.lift(v),ev=arr(g.n,i=>pow(b,g.d-i)),nr=g.norm(f);
        check(mod(dot(f,ev),pow(b*c,h))===q,"stress residue");
        const row=arr(g.n,i=>arr(h,t=>g.J[2*h+t][i]*pow(c,t)).reduce((x,y)=>x+y,0n));
        const P=dot(row,f),row2=dot(row,row);
        check(mod(P,pow(c,h))===q&&abs(P)>=q,"stress truncated evaluation");
        check(nr.realN*row2>=nr.realD*P*P,"dual bound");
        const B=arr(h,t=>choose(g.d,t)).reduce((x,y)=>x+y,0n);
        check(nr.realN*pow(2n,2*h)*BigInt(g.n)*B*B>=nr.realD*c*c,"uniform explicit bound");
        st.stress_checks++;
      }
    }
    for(const st of ms){st.max_rounding_loss=fmt(st.roundN)+"/"+fmt(st.roundD);delete st.roundN;delete st.roundD}
    s.metric=ms;summary.push(s);
  }
  return {limit:32,triples:triples.length,orders:summary};
}
console.log(JSON.stringify(main()));
