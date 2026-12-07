const S=1048576n;
function ab(x){return x<0n?-x:x}

function min(a,b){return a<b?a:b}

function max(a,b){return a>b?a:b}

function sqrt(n){if(n<0n)throw Error("sqrt");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}

function ceil(a,b){if(a<0n||b<=0n)throw Error("ceil");return (a+b-1n)/b}

function interval(a,b=a){return [a,b]}

function plus(a,b){return [a[0]+b[0],a[1]+b[1]]}

function times(a,b){const p=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]],lo=p.reduce(min),hi=p.reduce(max);return [lo>=0n?lo/S:-ceil(-lo,S),hi>=0n?ceil(hi,S):-((-hi)/S)]}

function absUpper(x){return max(ab(x[0]),ab(x[1]))}

function mulMatrix(a,b){return a.map(r=>b[0].map((_,j)=>r.map((v,k)=>times(v,b[k][j])).reduce(plus)))}

function rowNorm(a){return a.map(r=>r.map(absUpper).reduce((s,x)=>s+x,0n)).reduce(max)}

function validateRMS(x,r,ell,q){if(x.length===0||r<0n||ell<=r||q<0n)return false;return ell*ell<=x.reduce((s,v)=>s+v*v,0n)&&q*q*(ell-r)**2n>=BigInt(x.length)*S**4n}

function squareNorm(x){return x.reduce((s,v)=>s+v*v,0n)}

function make(t,k,l){const r=S/4n,R=(t+2n)*r;
 // first-stage cube coefficient k/S, second-stage l/S
 const p1=ceil(3n*k*r*r,S*S),p2=ceil(3n*l*R*R,S*S);
 const A=[[interval(S,S+p1),interval(t*S)],[interval(0n),interval(S,S+p1)]];
 const B=[[interval(S/2n,S/2n+p2),interval(-t*S/2n)],[interval(0n),interval(S/2n,S/2n+p2)]];
 const C=mulMatrix(B,A),q=rowNorm(C);
 return {r,R,p1,p2,A,B,C,q};
}

function checkCycle(t,k,l,c){
 if(t<1n||k<0n||l<0n||c.r<=0n||c.R<=0n||c.q>=S||c.q<0n)return false;
 if((t+1n)*c.r*S**3n+k*c.r**3n>c.R*S**3n)return false;
 if(c.p1*S*S<3n*k*c.r*c.r||c.p2*S*S<3n*l*c.R*c.R)return false;
 const A=[[interval(S,S+c.p1),interval(t*S)],[interval(0n),interval(S,S+c.p1)]];
 const B=[[interval(S/2n,S/2n+c.p2),interval(-t*S/2n)],[interval(0n),interval(S/2n,S/2n+c.p2)]];
 return rowNorm(mulMatrix(B,A))<=c.q;
}

function assert(x,m){if(!x)throw Error(m)}

function run(){
 let rms=0,rmsBad=0,rmsPoints=0,cycles=0,cycleBad=0,signWins=0,pairs=0,pts=0,examples=[];
 for(let i=0n;i<64n;i++){
  const x=Array.from({length:16},(_,j)=>(S/4n)*(1n+(i*7n+BigInt(j)*3n)%8n));
  const r=S/2n,ell=sqrt(squareNorm(x)),q=sqrt(16n*S**4n/(ell-r)**2n);
  const Q=q*q*(ell-r)**2n>=16n*S**4n?q:q+1n;
  assert(validateRMS(x,r,ell,Q),"RMS valid");rms++;
  assert(!validateRMS(x,r,ell+1n,Q),"RMS overstated center");rmsBad++;
  assert(!validateRMS(x,r,ell,Q-1n),"RMS understated gain");rmsBad++;
  for(let j=0;j<16;j++)for(const sign of [-1n,1n]){
   const y=x.slice();y[j]+=sign*r;
   assert(Q*Q*squareNorm(y)>=16n*S**4n,"RMS point bound");rmsPoints++;
  }
  const t=1n+i%4n,k=(1n+i%8n)*S/4096n,l=(1n+(i/8n)%8n)*S/4096n,c=make(t,k,l);
  assert(checkCycle(t,k,l,c),"cycle valid");cycles++;
  assert(rowNorm(c.A)*rowNorm(c.B)>=S*S,"naive bound");signWins++;
  assert(!checkCycle(t,k,l,{...c,q:c.q-1n}),"understated cycle gain");cycleBad++;
  assert(!checkCycle(t,k,l,{...c,p1:c.p1-1n}),"understated first derivative");cycleBad++;
  assert(!checkCycle(t,k,l,{...c,p2:c.p2-1n}),"understated second derivative");cycleBad++;
  assert(!checkCycle(t,k,l,{...c,R:c.r}),"undersized phase tube");cycleBad++;
  // Exact rational evaluations on 9x9 lattice. Denominator S^? use staged numerators.
  const den1=S**4n,den2=S*den1**3n*2n;
  const values=[];
  for(let a=-4n;a<=4n;a++)for(let b=-4n;b<=4n;b++){
   const x=a*c.r/4n,y=b*c.r/4n;
   const X=(x+t*y)*S**3n+k*x**3n,Y=y*S**3n+k*y**3n;
   assert(ab(X)*S<=c.R*den1&&ab(Y)*S<=c.R*den1,"phase tube sample");
   const U=(X-t*Y)*S*den1**2n+2n*l*X**3n,V=Y*S*den1**2n+2n*l*Y**3n;
   assert(max(ab(U),ab(V))*S<=c.r*den2,"cycle tube sample");pts++;
   values.push({x,y,U,V});
  }
  for(let a=0;a<values.length;a++)for(let b=0;b<a;b++){
    const v=values[a],w=values[b];
    assert(max(ab(v.U-w.U),ab(v.V-w.V))*S*S<=c.q*den2*max(ab(v.x-w.x),ab(v.y-w.y)),"pair gain sample");pairs++;
  }
  if(i===0n||i===63n)examples.push({shear:String(t),cycle_q:`${c.q}/${S}`,naive_product:`${rowNorm(c.A)*rowNorm(c.B)}/${S*S}`,rms_q:`${Q}/${S}`});
 }
 return {schema:"cert-dyn-05-v1",rms:{accepted:rms,invalid_rejected:rmsBad,pointwise_squared_checks:rmsPoints},cycle:{accepted:cycles,invalid_rejected:cycleBad,naive_product_failed_signed_pass:signWins,phase_and_return_checks:pts,pair_checks:pairs},examples,scope:"exact synthetic arithmetic; analytic RMS derivative and interval composition bridge separate; no native network claim",qpu_seconds:0};
}

console.log(JSON.stringify(run(),null,2));
