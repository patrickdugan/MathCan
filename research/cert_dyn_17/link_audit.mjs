function mn(a,b){return a<b?a:b}

function mx(a,b){return a>b?a:b}

function sum(xs){return xs.reduce((a,b)=>a+b,0n)}

function dot(a,b){return sum(a.map((x,i)=>x*b[i]))}

function lin(w,l,u,b=0n){return [b+sum(w.map((x,i)=>mn(x*l[i],x*u[i]))),b+sum(w.map((x,i)=>mx(x*l[i],x*u[i])))]}

function image(A,b,l,u){const r=A.map((a,i)=>lin(a,l,u,b[i]));return [r.map(x=>x[0]),r.map(x=>x[1])]}

function validBox(b){return b[0].length===b[1].length&&b[0].every((x,i)=>x<=b[1][i])}

function contains(outer,inner){return validBox(outer)&&validBox(inner)&&outer[0].length===inner[0].length&&inner[0].every((x,i)=>outer[0][i]<=x&&inner[1][i]<=outer[1][i])}

function check(A,b,input,claim,target,W,bias){
 if(!validBox(input)||!contains(claim,image(A,b,...input))||!contains(target,claim))return false;
 return W.every((w,i)=>lin(w,...target,bias[i])[0]>0n)
}

function run(){
 let state=20261207n;const rng=()=>state=(1664525n*state+1013904223n)%(1n<<32n);
 let cases=0,mutants=0,corners=0,marginChecks=0,directRecovered=0;
 for(let k=0;k<128;k++){
  const d=2+k%4,m=3+k%3;
  const l=Array.from({length:d},()=>rng()%17n-8n),u=l.map(x=>x+1n+rng()%8n);
  const A=Array.from({length:m},()=>l.map(()=>rng()%13n-6n)),b=Array.from({length:m},()=>rng()%17n-8n);
  const input=[l,u],out=image(A,b,l,u),padding=out[0].map(()=>1n+rng()%4n);
  const target=[out[0].map((x,i)=>x-padding[i]),out[1].map((x,i)=>x+padding[i])];
  const W=Array.from({length:4},()=>b.map(()=>rng()%11n-5n));
  if(W[0].every(x=>x===0n))W[0][0]=1n;
  const bias=W.map(w=>1n-lin(w,...target)[0]);
  if(!check(A,b,input,out,target,W,bias))throw Error("valid link");
  const badClaim=[out[0].slice(),out[1].slice()];badClaim[0][0]++;
  const badTarget=[target[0].slice(),target[1].slice()];badTarget[1][0]=out[1][0]-1n;
  const badMargin=bias.slice();badMargin[0]--;
  const badShape=[target[0].slice(1),target[1].slice(1)];
  for(const args of [[badClaim,target,bias],[out,badTarget,bias],[out,target,badMargin],[out,badShape,bias]]){
   if(check(A,b,input,args[0],args[1],W,args[2]))throw Error("invalid link accepted");mutants++;
  }
  // A stricter margin may certify on the direct propagated interval
  // even when the padded target box is too conservative.
  const directBias=W.map(w=>1n-lin(w,...out)[0]);
  if(!check(A,b,input,out,out,W,directBias))throw Error("direct link");
  if(!check(A,b,input,out,target,W,directBias))directRecovered++;
  for(let mask=0;mask<2**d;mask++){
   const x=l.map((v,j)=>mask>>j&1?u[j]:v),y=A.map((a,i)=>dot(a,x)+b[i]);
   if(!contains(out,[y,y])||!contains(target,[y,y]))throw Error("corner containment");
   corners++;
   for(let j=0;j<W.length;j++){
    if(dot(W[j],y)+bias[j]<=0n||dot(W[j],y)+directBias[j]<=0n)throw Error("corner margin");
    marginChecks+=2;
   }
  }
  cases++;
 }
 return {schema:"cert-dyn-17-link-v1",cases,validated_links:cases,direct_box_recovered_cases:directRecovered,invalid_link_or_margin_mutations_rejected:mutants,exact_corner_checks:corners,exact_margin_checks:marginChecks,scope:"constructed integer affine composition with exact box images and strict signed margins; native nonlinear enclosure is a separate implementation"};
}

console.log(JSON.stringify(run(),null,2));
