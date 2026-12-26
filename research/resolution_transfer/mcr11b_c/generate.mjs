// Node >=18, no dependencies; exact arithmetic. JSONL stdout, receipt stderr.
function generate(){
  const rows=[],stats={assertions:0,origin_cases:0,strata_cases:0,prior_covered:0,prior_unresolved_closed:0,origin_orders:{},strata_orders:{},recurrent_cases:0,matrix_power_checks:0,derivative_checks:0,symmetric_cases:0,angular_polynomial_checks:0};
  const ok=(v,m)=>{stats.assertions++;if(!v)throw Error(m)};
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const rat=(a,b)=>{const g=gcd(a,b);return b/g===1?String(a/g):`${a/g}/${b/g}`};
  const rec=(id,family,input,target,proof_hint,evidence)=>rows.push({id,family,input,target,proof_hint,evidence,provenance:"MathCan MCR-11B/C original synthetic exercises; classical reduced-rank geometry and real matrix-power analysis",lean_status:"unverified",corpus_status:"raw_unpartitioned",evaluation_eligible:false});
  function origin(m,r,n){
    if(m===0||r===0||n===0)return {twice_threshold:0,order:0,identically_zero:true,weights:[],candidate_costs:[],minimizers:[]};
    const p=Math.max(m,r),q=Math.min(m,r),weights=Array.from({length:q},(_,i)=>p-q+2*i+1);
    const threshold=weights.reduce((s,w)=>s+Math.min(w,n),0),order=1+weights.filter(w=>w===n).length;
    const candidates=Array.from({length:q+1},(_,j)=>(m-j)*(r-j)+n*j),best=Math.min(...candidates),minimizers=candidates.flatMap((v,j)=>v===best?[j]:[]);
    ok(best===threshold&&minimizers.length===order,"rank cost / spectral weights");
    ok(minimizers.length===1||minimizers.length===2&&minimizers[1]===minimizers[0]+1,"convex rank cost");
    for(let j=0;j<q;j++)ok(candidates[j+1]-candidates[j]===n-m-r+2*j+1,"quadratic finite difference");
    const transposeCosts=Array.from({length:Math.min(n,r)+1},(_,j)=>(n-j)*(r-j)+m*j);
    const tb=Math.min(...transposeCosts);ok(tb===threshold&&transposeCosts.filter(x=>x===tb).length===order,"transpose symmetry");
    // Compare to known reduced-rank regression formula for zero true rank.
    let eightLambda;
    if(m>n+r)eightLambda=4*n*r;
    else if(n>m+r)eightLambda=4*m*r;
    else if(r>m+n)eightLambda=4*m*n;
    else eightLambda=2*r*(m+n)-(m-n)**2-r*r+(m+n+r)%2;
    ok(eightLambda===4*threshold,"classical piecewise formula disagreement");
    return {twice_threshold:threshold,order,identically_zero:false,weights,candidate_costs:candidates,minimizers};
  }
  for(let m=1;m<=6;m++)for(let r=1;r<=6;r++)for(let n=1;n<=6;n++){
    const t=origin(m,r,n);
    if(m===n&&n===r)ok(t.twice_threshold===Math.ceil(3*m*m/4)&&t.order===1+m%2,"square control");
    if(r===1)ok(t.twice_threshold===Math.min(m,n)&&t.order===(m===n?2:1),"rank-one control");
    stats.origin_cases++;stats.origin_orders[t.order]=(stats.origin_orders[t.order]||0)+1;
    rec(`MCR11B-O-${m}-${r}-${n}`,"matrix_product_origin",{m,r,n,field:"real",loss:"||AB||_F^2",base:"A=B=0",density:"locally bounded above and below by positive constants"},{...t,threshold:rat(t.twice_threshold,2)},"Integrate B in singular-vector coordinates of A; the ordered squared singular values carry increasing Vandermonde exponents. Add the smaller of the two radial exponents; equality produces a logarithm. Alternatively minimize the convex quadratic rank cost.","exact integer spectral-weight, rank-cost, transpose and classical piecewise threshold comparison; analytic proof in README");
  }
  for(let m=1;m<=4;m++)for(let n=1;n<=4;n++)for(let r=1;r<=3;r++)for(let a=0;a<=Math.min(m,r);a++)for(let b=0;b<=Math.min(n,r-a);b++){
    const L=a*n+(m-a)*b,mp=m-a,np=n-b,k=r-a-b,t=origin(mp,k,np);
    const order=t.identically_zero?1:t.order,twice=L+t.twice_threshold;
    ok(twice>0,"empty singular loss");
    if(t.identically_zero){ok(L>0&&order===1,"regular residual");stats.prior_covered++}
    else if(k===1){ok(twice===L+Math.min(mp,np)&&order===(mp===np?2:1),"prior rank-one residual");stats.prior_covered++}
    else stats.prior_unresolved_closed++;
    const whole=origin(m,r,n);
    ok(twice>=whole.twice_threshold,"stratum more singular than origin");
    if(twice===whole.twice_threshold)ok(order<=whole.order,"stratum divergence exceeds origin");
    stats.strata_cases++;stats.strata_orders[order]=(stats.strata_orders[order]||0)+1;
    rec(`MCR11B-Z-${m}-${n}-${r}-${a}-${b}`,"completed_zero_product_stratum",{m,n,r,a,b,field:"real",condition:"rank A=a, rank B=b, AB=0"},{regular_squares:L,residual_shape:[mp,k,np],residual:t,twice_threshold:twice,threshold:rat(twice,2),divergence_order:order,previously_unresolved:!t.identically_zero&&k>=2},"Use MCR-11 Schur chart to separate regular squares and a residual zero-origin matrix product. Multiply heat integrals, then apply the singular-value formula. The identically zero residual contributes a constant heat integral.","exact dimension arithmetic and spectral/rank formula replay, previous formula regression, comparison with origin");
  }
  ok(stats.strata_cases===264&&stats.prior_covered===208&&stats.prior_unresolved_closed===56,"prior corpus closure");
  // BigInt exact matrix identities. 2x2 matrices are row-major.
  const I=[1n,0n,0n,1n],Z=[0n,0n,0n,0n],N=[0n,1n,0n,0n];
  const add=(a,b)=>a.map((v,i)=>v+b[i]),scale=(a,c)=>a.map(v=>v*c);
  const mul=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]];
  const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
  const pow=(a,k)=>{let z=I;for(let i=0;i<k;i++)z=mul(z,a);return z};
  const trace=a=>a[0]+a[3],det=a=>a[0]*a[3]-a[1]*a[2];
  function f(k,t,d){if(k===0)return 0n;if(k===1)return 1n;let a=0n,b=1n;for(let i=1;i<k;i++){const c=t*b-d*a;a=b;b=c}return b}
  function binom(n,k){if(k<0||k>n)return 0n;let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a}
  function explicit(k,t,d){if(k===0)return 0n;let s=0n;for(let j=0;2*j<=k-1;j++)s+=(-d)**BigInt(j)*binom(k-1-j,j)*t**BigInt(k-1-2*j);return s}
  const serial=a=>a.map(String);
  for(let k=2;k<=12;k++){
    // Weighted charts: near a nonzero nilpotent, radial and angular branches.
    const a=3,b=2*(k-1),c=2,d=k,cmp=a*d-c*b;
    const nt=cmp<=0?[a,b]:[c,d],no=cmp===0?2:1;
    const radial=[2,k],tie=nt[0]*radial[1]===nt[1]*radial[0];
    const ot=nt[0]*radial[1]<=nt[1]*radial[0]?nt:radial,oo=tie?no+1:nt[0]*radial[1]<nt[1]*radial[0]?no:1;
    ok(rat(...nt)===(k===2?"1":k===3?"2/3":k===4?"1/2":rat(3,2*(k-1))),"nonzero nilpotent threshold");
    ok(oo===(k===4?3:k<=3?2:1),"origin multiplicity");
    for(let x=-1;x<=1;x++)for(let y=-1;y<=1;y++)for(let z=-1;z<=1;z++)for(let w=-1;w<=1;w++){
      const A=[x,y,z,w].map(BigInt),t=trace(A),d=det(A),F=f(k,t,d),G=-d*f(k-1,t,d);
      ok(eq(pow(A,k),add(scale(A,F),scale(I,G))),"Cayley-Hamilton identity");
      ok(F===explicit(k,t,d)&&G===-d*explicit(k-1,t,d),"recurrence / polynomial mismatch");
      ok((F===0n&&G===0n)===(t===0n&&d===0n),"common coefficient zero");
      // weighted homogeneity
      const u=2n;
      ok(f(k,u*t,u*u*d)===u**BigInt(k-1)*F,"weighted scaling");
      stats.matrix_power_checks++;
    }
    for(let t=-3;t<=3;t++)for(let d=-3;d<=3;d++){
      const x=BigInt(t),y=BigInt(d);
      ok(f(k,x,y)===explicit(k,x,y),"angular formula");
      if(x||y)ok(!(f(k,x,y)===0n&&y*f(k-1,x,y)===0n),"angular common zero");
      stats.angular_polynomial_checks++;
    }
    // Independent noncommutative polynomial multiplication for coefficients of (A+hH)^k.
    for(const A of [Z,N,I,[1n,2n,3n,4n]])for(const H of [I,[0n,0n,1n,0n],[1n,-2n,3n,1n]]){
      let P=[I];for(let j=0;j<k;j++){const Q=Array.from({length:j+2},()=>Z);for(let l=0;l<P.length;l++){Q[l]=add(Q[l],mul(P[l],A));Q[l+1]=add(Q[l+1],mul(P[l],H))}P=Q}
      let D=Z;for(let j=0;j<k;j++)D=add(D,mul(mul(pow(A,j),H),pow(A,k-1-j)));
      ok(eq(P[1],D)&&eq(P[0],pow(A,k))&&eq(P[k],pow(H,k)),"noncommutative power derivative");
      ok(eq(P.reduce(add,Z),pow(add(A,H),k)),"polynomial replay");
      if(eq(A,N)){
        const expected=k===2?add(mul(N,H),mul(H,N)):k===3?mul(mul(N,H),N):Z;
        ok(eq(D,expected),"nilpotent derivative");
      }
      stats.derivative_checks++;
    }
    const poly=Array.from({length:Math.floor((k-1)/2)+1},(_,j)=>({trace_power:k-1-2*j,det_power:j,coefficient:String((j%2?-1n:1n)*binom(k-1-j,j))}));
    stats.recurrent_cases++;
    rec(`MCR11C-P${k}`,"shared_weight_2x2_power",{dimension:2,k,field:"real",loss:"||A^k||_F^2",base_points:["zero matrix","nonzero nilpotent Jordan block"],density:"locally bounded above and below by positive constants"},{nonzero_nilpotent:{threshold:rat(...nt),divergence_order:no,jacobian_rank:k===2?2:k===3?1:0},origin:{threshold:rat(...ot),divergence_order:oo,jacobian_rank:0},weighted_trace_determinant_polynomial:poly,symmetric_origin:{threshold:rat(3,2*k),divergence_order:1}},"Use Cayley-Hamilton A^k=f_k(tr,det)A-det*f_(k-1)I. At nonzero nilpotents trace/determinant are local transverse coordinates. Weighted charts (1,2) have simple angular zeros and a second coefficient bounded away from zero there. At the origin use ordinary radial homogeneity and the angular nilpotent locus.","exact BigInt recurrence, explicit polynomials, matrix powers and noncommutative derivatives; analytic integrability proof separate");
  }
  // Symmetric shared-weight controls: the spectral norm comparison is exact.
  let seed=0x11bc2017;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
  for(let d=1;d<=6;d++)for(let k=2;k<=8;k++){
    const A=Array.from({length:d},()=>Array(d).fill(0n));for(let i=0;i<d;i++)for(let j=i;j<d;j++)A[i][j]=A[j][i]=BigInt(rnd(7)-3);
    const mm=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,x,l)=>s+x*B[l][j],0n)));
    const norm=A=>A.flat().reduce((s,x)=>s+x*x,0n);
    let P=A;for(let i=1;i<k;i++)P=mm(P,A);
    const a=norm(A),b=norm(P),p=a**BigInt(k);ok(b<=p&&p<=BigInt(d)**BigInt(k-1)*b,"symmetric spectral norm comparison");
    stats.symmetric_cases++;
    rec(`MCR11C-S${d}-${k}`,"symmetric_shared_weight_power",{d,k,symmetric_matrix:A.map(serial),field:"real",loss:"||A^k||_F^2"},{parameter_dimension:d*(d+1)/2,norm_squared:String(a),power_norm_squared:String(b),threshold:rat(d*(d+1),4*k),divergence_order:1},"Spectral theorem and power-mean inequalities give d^(1-k)||A||_F^(2k)<=||A^k||_F²<=||A||_F^(2k). Radial integration in the symmetric-matrix parameter space gives the threshold.","exact integer matrix multiplication and norm inequalities; spectral/radial analytic argument separate");
  }
  ok(rows.length===533&&new Set(rows.map(r=>r.id)).size===533,"record count");
  return {rows,stats};
}
const result=generate();
for(const row of result.rows)console.log(JSON.stringify(row));
console.error(JSON.stringify(result.stats,null,2));
