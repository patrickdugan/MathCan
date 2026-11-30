function auditMultigraded(){
  const q=17,d=4,k=2,n=d*k;
  const mod=x=>(x%q+q)%q;
  const pow=(a,e)=>{let t=1;for(let i=0;i<e;i++)t=mod(t*a);return t};
  const roots=Array.from({length:q},(_,a)=>a).filter(a=>pow(a,d)===q-1);
  const check=(cond,msg)=>{if(!cond)throw Error(msg)};
  function mons(n,D){if(n===1)return D>=0&&D<q?[[D]]:[];let out=[];for(let a=0;a<=Math.min(D,q-1);a++)for(const b of mons(n-1,D-a))out.push([a,...b]);return out}
  const key=a=>a.join(",");
  const degree=a=>Array.from({length:d},(_,c)=>a[c*k]+a[c*k+1]);
  const sum=a=>a.reduce((x,y)=>x+y,0);
  function rank(rows,w){let A=rows.map(a=>a.map(mod)),i=0;for(let j=0;j<w&&i<A.length;j++){let t=i;while(t<A.length&&!A[t][j])t++;if(t===A.length)continue;[A[i],A[t]]=[A[t],A[i]];let inv=pow(A[i][j],q-2);for(let v=j;v<w;v++)A[i][v]=mod(A[i][v]*inv);for(t=i+1;t<A.length;t++){let f=A[t][j];if(f)for(let v=j;v<w;v++)A[t][v]=mod(A[t][v]-f*A[i][v]);}i++}return i}
  function contraction(support,r,coeff,j){
    const D=sum(support[0]),allowed=new Set(support.map(key));
    const input=mons(n,D).filter(a=>allowed.has(key(degree(a))));
    const output=mons(n,D-r),factors=mons(n,r);
    const fact=x=>{let t=1;for(let i=1;i<=x;i++)t*=i;return t};
    const weights=factors.map(a=>{let v=fact(r)/a.reduce((t,e)=>t*fact(e),1);for(let i=0;i<n;i++)v=mod(v*pow(mod(coeff[i]*pow(roots[Math.floor(i/k)],j)),a[i]));return v});
    const lookup=new Map(factors.map((a,i)=>[key(a),weights[i]]));
    const rows=output.map(b=>input.map(a=>lookup.get(key(a.map((v,i)=>v-b[i])))??0));
    return {rows,output,input};
  }
  const cases=[
    {support:[[1,1,1,1]],r:2},{support:[[1,1,1,1]],r:3},
    {support:[[2,2,1,1]],r:2},{support:[[2,2,1,1]],r:3},
    {support:[[3,0,0,0],[0,3,0,0]],r:2},
    {support:[[2,1,1,0],[1,2,1,0]],r:2},
    {support:[[2,1,1,1],[1,2,1,1]],r:3}
  ];
  const coeffs=[[1,1,1,1,1,1,1,1],[1,2,3,4,5,6,7,8],[0,1,2,0,0,3,4,0],[1,0,0,0,2,1,3,5]];
  const records=[];let scalingChecks=0;
  for(const c of cases)for(let ci=0;ci<coeffs.length;ci++){
    const maps=Array.from({length:d},(_,j)=>contraction(c.support,c.r,coeffs[ci],j));
    const {input,output}=maps[0];const single=rank(maps[0].rows,input.length);const block=rank(maps.flatMap(m=>m.rows),input.length);
    if(c.support.length===1){
      check(single===block,"fixed sector rank equality");
      for(let j=0;j<d;j++)for(let b=0;b<output.length;b++){
        const delta=c.support[0].map((a,i)=>a-degree(output[b])[i]);
        if(delta.some(x=>x<0)){check(maps[j].rows[b].every(x=>x===0),"unsupported row");continue}
        let ch=1;for(let i=0;i<d;i++)ch=mod(ch*pow(roots[i],delta[i]*j));
        check(maps[j].rows[b].every((v,i)=>v===mod(ch*maps[0].rows[b][i])),"pointwise scaling");scalingChecks++;
      }
    }
    records.push({support:c.support,r:c.r,coefficient_case:ci,dimension:input.length,single_rank:single,orbit_rank:block});
  }
  check(records.length===28&&scalingChecks===3152,"receipt count");
  check(records[20].single_rank===13&&records[20].orbit_rank===16,"quadratic control");
  check(records[24].single_rank===18&&records[24].orbit_rank===24,"cubic control");
  return {field:q,roots,scope:"abstract polynomial contraction only",scalingChecks,cases:records};
}
console.log(JSON.stringify(auditMultigraded(), null, 2));
