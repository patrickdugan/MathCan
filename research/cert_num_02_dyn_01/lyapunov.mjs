function mm(a,b){return a.map(r=>b[0].map((_,j)=>r.reduce((s,x,k)=>s+x*b[k][j],0n)))}

function tr(a){return a[0].map((_,j)=>a.map(r=>r[j]))}

function sm(a,k){return a.map(r=>r.map(x=>x*k))}

function sub(a,b){return a.map((r,i)=>r.map((x,j)=>x-b[i][j]))}

function det(a){return a[0][0]*a[1][1]-a[0][1]*a[1][0]}

function symmetric(a){return Array.isArray(a)&&a.length===2&&a.every(r=>Array.isArray(r)&&r.length===2&&r.every(x=>typeof x==="bigint"))&&a[0][1]===a[1][0]}

function spd(a){return symmetric(a)&&a[0][0]>0n&&det(a)>0n}

function psd(a){return symmetric(a)&&a[0][0]>=0n&&a[1][1]>=0n&&det(a)>=0n}

function certificate(A,d,P,n,m){
 if(!Array.isArray(A)||A.length!==2||!A.every(r=>Array.isArray(r)&&r.length===2&&r.every(x=>typeof x==="bigint"))||d<=0n||m<=0n||n<0n||n>=m||!spd(P))return false;
 return psd(sub(sm(P,n*d*d),sm(mm(mm(tr(A),P),A),m)))
}

function energy(P,x){return mm([x],mm(P,x.map(v=>[v])))[0][0]}

function mv(A,x){return mm(A,x.map(v=>[v])).map(r=>r[0])}

function abs(a){return a<0n?-a:a}

function assert(x,m){if(!x)throw Error(m)}

function run(){
 let accepted=0,rejected=0,weightedFails=0,tight=0,grid=0,robust=0;
 let examples=[];
 // Each matrix is S^-1 [[u,v],[-v,u]] S / d with a non-orthogonal shear.
 // u,v vary over distinct stable rotations; t ensures |A00|>=d.
 const pairs=[[3n,3n,5n],[4n,3n,6n],[5n,4n,7n],[5n,5n,8n],[6n,5n,9n],[7n,6n,10n],[7n,7n,11n],[8n,7n,12n]];
 for(const [u,v,d] of pairs)for(let t=1n;t<=8n;t++){
  const S=[[1n,t],[0n,1n]],Si=[[1n,-t],[0n,1n]],R=[[u,v],[-v,u]],A=mm(mm(Si,R),S),P=mm(tr(S),S);
  const n=u*u+v*v,m=d*d;
  assert(certificate(A,d,P,n,m),"valid quadratic witness");accepted++;
  assert(abs(A[0][0])>=d,"one-step weighted bound");weightedFails++;
  const diff=sub(sm(P,n*d*d),sm(mm(mm(tr(A),P),A),m));
  assert(diff.every(r=>r.every(x=>x===0n)),"tight matrix equality");tight++;
  for(const [badP,badN,badM] of [[P,n-1n,m],[[[P[0][0],P[0][1]],[P[1][0],P[1][1]-1n]],n,m],[[[0n,0n],[0n,1n]],n,m],[P,m,m]]){
    assert(!certificate(A,d,badP,badN,badM),"accepted false certificate");rejected++;
  }
  // Independent finite evaluation of the quadratic energy identity.
  for(let i=-4n;i<=4n;i++)for(let j=-4n;j<=4n;j++){
    const x=[i,j],y=mv(A,x);
    assert(m*energy(P,y)===n*d*d*energy(P,x),"energy identity sample");grid++;
  }
  // Squared contraction n/m <= (19/20)^2 for these examples, with slack.
  // For a disturbance ||e||_P <= 1/20 and R=1, radius remains <=1.
  assert(400n*n<=361n*m,"robust radius bound");robust++;
  if(t===1n&&examples.length<4)examples.push({A_numerators:A.map(r=>r.map(String)),denominator:String(d),P:P.map(r=>r.map(String)),q_squared:`${n}/${m}`,weighted_lower_bound:`${abs(A[0][0])}/${d}`});
 }
 return {schema:"cert-dyn-02-v1",accepted,invalid_rejected:rejected,all_positive_diagonal_weighted_infinity_one_step_fail:weightedFails,exact_energy_equalities:tight,finite_energy_checks:grid,robust_invariance_certificates:robust,examples,scope:"constructed 2D real-linear systems, exact integer PSD check, no native checkpoint",qpu_seconds:0}
}

console.log(JSON.stringify(run(),null,2));
