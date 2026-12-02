function audit() {
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const mod=(x,q)=>(x%q+q)%q;
  const pow=(a,k,q)=>{let v=1;for(let i=0;i<k;i++)v=v*a%q;return v};
  function mons(n,D,q) {
    if(n===1)return D>=0&&D<q?[[D]]:[];
    let out=[];for(let a=0;a<=Math.min(D,q-1);a++)for(const tail of mons(n-1,D-a,q))out.push([a,...tail]);return out;
  }
  function shifted(n,D,q,rs){
    const M=mons(n,D,q), N=M.length, index=new Map(M.map((a,i)=>[a.join(),i]));
    assert(N<30,"toy size cap");
    const req=M.map((a,i)=>{let mask=1<<i;for(let j=1;j<n;j++)for(let k=0;k<j;k++)if(a[j]&&a[k]<q-1){const b=a.slice();b[j]--;b[k]++;mask|=1<<index.get(b.join());}return mask});
    let count=0, checks=0, min={};
    for(let mask=1;mask<(1<<N);mask++){
      let okay=true,h=0;for(let i=0;i<N;i++)if(mask&(1<<i)){h++;if((mask&req[i])!==req[i]){okay=false;break}}
      if(!okay)continue;count++;
      for(const r of rs){let a=0;for(let i=0;i<N;i++)if((mask&(1<<i))&&M[i][0]>=r)a++;
        assert(BigInt(h)**BigInt(D-r)<=BigInt(r+1)**BigInt(D-r)*BigInt(a)**BigInt(D),"shadow inequality");checks++;const ratio=a/Math.pow(h/(r+1),1-r/D);min[r]=Math.min(min[r]??Infinity,ratio);
      }
    }
    return {n,D,q,monomials:N,nonempty_shifted_families:count,inequalities:checks,min_ratio:min};
  }
  function rank(rows,q){let A=rows.map(a=>a.map(x=>mod(x,q))),i=0;const n=A[0]?.length??0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[k],A[i]]=[A[i],A[k]];const inv=pow(A[i][j],q-2,q);for(let t=j;t<n;t++)A[i][t]=mod(A[i][t]*inv,q);for(k=i+1;k<A.length;k++){let f=A[k][j];if(f)for(let t=j;t<n;t++)A[k][t]=mod(A[k][t]-f*A[i][t],q)}i++}return i}
  function rows2(a,b){return [[b*b*b,3*a*b*b,3*a*a*b,a*a*a,0],[0,b*b*b,3*a*b*b,3*a*a*b,a*a*a]]}
  const q=17, roots=Array.from({length:q},(_,i)=>i).filter(z=>pow(z,8,q)===q-1);
  assert(roots.length===8,"split roots");
  let scalar_checks=0;
  for(const z of roots)for(let a=0;a<q;a++)for(let b=0;b<q;b++){
    if(a===0&&b===0)continue;
    let rows=[];
    for(let j=0;j<8;j++){const t=pow(z,j,q);rows.push(...rows2(a*t%q,b*t%q))}
    assert(rank(rows,q)===2,"one eigenspace");scalar_checks++;
  }
  function padded(rows,c,s){return rows.map(row=>Array.from({length:5*s},(_,i)=>i>=5*c&&i<5*c+5?row[i-5*c]:0))}
  const support=[];
  for(const s of [1,2,4,8]){
    const one=[],block=[],controls=[];
    for(let c=0;c<s;c++){one.push(...padded(rows2(1,1),c,s));for(let j=0;j<8;j++){const t=pow(roots[c],j,q);block.push(...padded(rows2(t,t),c,s))}for(const [a,b] of [[1,0],[0,1],[1,1]])controls.push(...padded(rows2(a,b),c,s));}
    const record={occupied_components:s,dimension:5*s,single_row_rank:rank(one,q),eight_shift_rank:rank(block,q),three_direction_control_rank:rank(controls,q)};
    assert(record.single_row_rank===2*s&&record.eight_shift_rank===2*s&&record.three_direction_control_rank===5*s,"support control");support.push(record);
  }
  return {scope:"abstract homogeneous contraction maps only; no decoding or real cryptographic data",shadow:[shifted(3,4,5,[2,3]),shifted(3,5,5,[2,3,4]),shifted(2,6,7,[2,3,4,5])],scalar_checks,roots,support};
}
console.log(JSON.stringify(audit(), null, 2));
