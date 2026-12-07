const K=2560n;

function sq(x){return x*x}

function norm2(x){return sq(x[0])+sq(x[1])}

function valid(f,c){
 const {u,v,d,k,alpha,p,r,e,h,bias}=f;
 const {rho,cubic,beta,eps,q,margin}=c;
 if(d<=0n||k<0n||alpha<0n||Object.values(c).some(x=>x<0n)||q>=K)return false;
 return (sq(u)+sq(v))*sq(K)<=sq(rho*d)&&
   3n*k*K<=512n*cubic&&
   sq(alpha*K)*norm2(p)*norm2(r)<=sq(beta*128n*25n)&&
   norm2(e)*sq(K)<=sq(eps*256n)&&
   rho+cubic+beta<=q&&q+eps<=K&&
   bias*K>=40n*margin&&norm2(h)*sq(K)<=sq(bias*K-40n*margin);
}

function evalNum(f,w,D){
 const {u,v,d,k,alpha,p,r,e}=f,[x,y]=w;
 const dot=r[0]*x+r[1]*y;
 return [(u*x+v*y)*(D/(4n*d))+k*x*x*x*(D/(64n*512n))+alpha*p[0]*dot*(D/(128n*25n*4n))+e[0]*(D/256n),
         (-v*x+u*y)*(D/(4n*d))+k*y*y*y*(D/(64n*512n))+alpha*p[1]*dot*(D/(128n*25n*4n))+e[1]*(D/256n)];
}

function run(){
 const rot=[[3n,3n,5n],[4n,3n,6n],[5n,4n,7n],[5n,5n,8n],[6n,5n,9n],[7n,6n,10n],[7n,7n,11n],[8n,7n,12n]];
 const dirs=[[5n,0n],[0n,5n],[3n,4n],[-4n,3n]];
 const pts=[];for(let x=-4n;x<=4n;x++)for(let y=-4n;y<=4n;y++)if(x*x+y*y<=16n)pts.push([x,y]);
 let accept=0,reject=0,pointChecks=0,pairChecks=0;
 let minSlack=K,minMargin=K,examples=[];
 for(const [u,v,d] of rot)for(let t=1n;t<=8n;t++){
  const k=1n+(t-1n)%4n,alpha=1n+(t-1n)%2n, p=dirs[Number((t-1n)%4n)],r=dirs[Number((t+1n)%4n)];
  const e=[(t%2n?1n:-2n),0n],h=[3n,4n],bias=10n; // readout (10+3w1+4w2)/40
  const f={u,v,d,k,alpha,p,r,e,h,bias};
  const c={rho:2432n,cubic:15n*k,beta:20n*alpha,eps:10n*(e[0]<0n?-e[0]:e[0]),q:2432n+15n*k+20n*alpha,margin:320n};
  if(!valid(f,c))throw Error("valid rejected");accept++;
  for(const [key,x] of [["rho",0n],["cubic",c.cubic-1n],["beta",c.beta-1n],["eps",c.eps-1n],["q",c.q-1n],["margin",c.margin+1n],["q",K-c.eps+1n]]){
   if(valid(f,{...c,[key]:x}))throw Error("mutant accepted "+key);reject++;
  }
  const slack=K-c.q-c.eps;if(slack<minSlack)minSlack=slack;
  if(c.margin<minMargin)minMargin=c.margin;
  const D=64n*d*512n*128n*25n*256n;
  const ys=pts.map(w=>evalNum(f,w,D));
  for(let i=0;i<pts.length;i++){
   const [x,y]=ys[i];
   if(norm2(ys[i])>D*D)throw Error("invariance sample");
   if((bias*D+h[0]*x+h[1]*y)*K<40n*c.margin*D)throw Error("readout sample");
   pointChecks++;
   for(let j=0;j<i;j++){
    const dy=[x-ys[j][0],y-ys[j][1]],dx=[pts[i][0]-pts[j][0],pts[i][1]-pts[j][1]];
    if(norm2(dy)*sq(4n*K)>sq(c.q*D)*norm2(dx))throw Error("pair Lipschitz sample");
    pairChecks++;
   }
  }
  if(t===1n||t===8n)examples.push({rotation:[u,v,d].map(String),shear:String(t),cubic:`${k}/512`,rank_one_norm:`${alpha}/128`,q:`${c.q}/${K}`,residual:`${c.eps}/${K}`,slack:`${slack}/${K}`});
 }
 return {schema:"cert-dyn-03-v1",cases:accept,invalid_witness_mutations_rejected:reject,unit_disk_lattice_points:pts.length,invariance_and_margin_checks:pointChecks,pairwise_lipschitz_checks:pairChecks,minimum_invariance_slack:`${minSlack}/${K}`,uniform_readout_margin:`${minMargin}/${K}`,examples,scope:"synthetic nonlinear maps in shear-metric coordinates; analytic component bounds and exact finite checks, no native neural-network claim",qpu_seconds:0};
}

console.log(JSON.stringify(run(),null,2));
