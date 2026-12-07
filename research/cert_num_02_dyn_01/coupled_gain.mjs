const K=128n, D=64n*16n*K;
function abs(x){return x<0n?-x:x}

function max(a,b){return a>b?a:b}

function ceil(a,b){return (a+b-1n)/b}

function cert(f,c){
 const {a0,b,c0,d0,k,l,e1,e2}=f;
 const {a,B,C,d,q,r1,r2,E1,E2,m}=c;
 if(Object.values(c).some(x=>x<0n)||r1!==4n||r2!==1n||q>=K)return false;
 return a>=abs(a0)+3n*abs(k)&&d>=abs(d0)+3n*abs(l)&&B>=abs(b)&&C>=abs(c0)&&
 E1>=abs(e1)&&E2>=abs(e2)&&a*r1+B*r2<=q*r1&&C*r1+d*r2<=q*r2&&
 a*r1+B*r2+E1<=K*r1&&C*r1+d*r2+E2<=K*r2&&
 8n-r1-2n*r2>=m;
}

function gain(a,b,c,d){
 for(let q=max(a,d)+1n;q<K;q++){
  if(b*c<=(q-a)*(q-d))return {q,w1:b,w2:q-a};
 }
 return null;
}

function F(f,x,y){
 const {a0,b,c0,d0,k,l,e1,e2}=f;
 // x,y are numerators over 4. Cubic 1/(16K) and 1/K, respectively.
 return [a0*x*(D/(4n*K))+b*y*(D/(4n*K))+k*x*x*x*(D/(64n*16n*K))+e1*(D/K),
 c0*x*(D/(4n*K))+d0*y*(D/(4n*K))+l*y*y*y*(D/(64n*K))+e2*(D/K)];
}

function check(ok,msg){if(!ok)throw Error(msg)}

function run(){
 let accepted=0,invalid=0,pairChecks=0,pointChecks=0,badFeedback=0,improvements=0,unweightedFail=0;
 let minSlack=K,examples=[];
 for(let i=0n;i<64n;i++){
  const f={a0:16n+i%8n,b:144n+i%16n,c0:2n+i%7n,d0:20n+i%9n,k:1n+i%3n,l:1n+i%4n,e1:(i%2n?4n:-4n)*(1n+i%3n),e2:i%2n?2n:-2n};
  const a=f.a0+3n*f.k,d=f.d0+3n*f.l,B=f.b,C=f.c0,r1=4n,r2=1n,E1=abs(f.e1),E2=abs(f.e2);
  const q=max(ceil(a*r1+B,r1),4n*C+d),w={a,B,C,d,q,r1,r2,E1,E2,m:2n};
  check(cert(f,w),"valid");
  accepted++;
  check(a+B>=K,"unweighted");unweightedFail++;
  const opt=gain(a,B,C,d);
  check(opt&&a*opt.w1+B*opt.w2<=opt.q*opt.w1&&C*opt.w1+d*opt.w2<=opt.q*opt.w2,"optimized weights");
  if(opt.q<q)improvements++;
  const badB=(K-a)*(K-d)/C+1n;
  check((K-a)*(K-d)-badB*C<0n,"unstable linear paired control");
  check(gain(a,badB,C,d)===null,"unstable gain");
  badFeedback++;
  for(const [key,z] of [["a",a-1n],["B",B-1n],["C",C-1n],["d",d-1n],["q",q-1n],["E1",E1-1n],["E2",E2-1n],["m",3n]]){
   check(!cert(f,{...w,[key]:z}),"mutant "+key);invalid++;
  }
  const pts=[];
  for(let x=-16n;x<=16n;x+=4n)for(let y=-4n;y<=4n;y++)pts.push({x,y,v:F(f,x,y)});
  for(let j=0;j<pts.length;j++){
   const {x,y,v}=pts[j];
   check(abs(v[0])<=4n*D&&abs(v[1])<=D&&8n*D+v[0]+2n*v[1]>=2n*D,"point envelope");pointChecks++;
   for(let k=0;k<j;k++){
    const p=pts[k],dx=abs(x-p.x),dy=abs(y-p.y);
    check(abs(v[0]-p.v[0])*4n*K<=D*(a*dx+B*dy)&&abs(v[1]-p.v[1])*4n*K<=D*(C*dx+d*dy),"pair envelope");
    pairChecks++;
   }
  }
  const slack=minBig(K*r1-(a*r1+B*r2+E1),K*r2-(C*r1+d*r2+E2));
  minSlack=minBig(minSlack,slack);
  if(i===0n||i===63n)examples.push({gains:[[a,B],[C,d]].map(r=>r.map(x=>`${x}/${K}`)),box:[4,1],q:`${q}/${K}`,optimized_q:`${opt.q}/${K}`,optimized_weights:[String(opt.w1),String(opt.w2)],unstable_reverse_gain:`${badB}/${K}`});
 }
 return {schema:"cert-dyn-04-v1",accepted,invalid_witness_mutations_rejected:invalid,unweighted_one_step_failed:unweightedFail,optimized_weights_improved_bound:improvements,unstable_same_first_column_controls:badFeedback,point_checks:pointChecks,pair_checks:pairChecks,minimum_coordinate_invariance_slack:`${minSlack}/${K}`,readout_margin:"1/8",examples,scope:"synthetic coupled scalar blocks; finite integer reference, analytic uniform gain proof separate",qpu_seconds:0};
}

function minBig(a,b){return a<b?a:b}
console.log(JSON.stringify(run(),null,2));
