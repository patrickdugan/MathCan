function floor(n,d){if(d<=0n)throw Error("scale");return n>=0n?n/d:-((-n+d-1n)/d)}

function ceil(n,d){return -floor(-n,d)}

function min(a,b){return a<b?a:b}

function max(a,b){return a>b?a:b}

function lowerProducts(a,b,c,d){return min(min(a*c,a*d),min(b*c,b*d))}

function run(){
 let state=20261208n;const rng=()=>state=(6364136223846793005n*state+1442695040888963407n)&((1n<<64n)-1n);
 const S=1n<<30n;let boxes=0,corners=0,large=0,negative=0,mutants=0;
 for(const shift of [0n,12n,20n]){
  const F=1n<<shift;
  for(let k=0;k<64;k++){
   const n=2+k%4;
   const L=Array.from({length:n},()=>rng()%(1n<<56n)-(1n<<55n)),U=L.map(x=>x+rng()%(1n<<40n));
   const D=L.map(()=>-1n-rng()%(1n<<20n)),E=L.map(()=>1n+rng()%(1n<<20n));
   const ls=L.map(x=>floor(x,F)),us=U.map(x=>ceil(x,F));
   let sum=0n;for(let i=0;i<n;i++){if(ls[i]*F>L[i]||us[i]*F<U[i])throw Error("scale ingress");sum+=lowerProducts(ls[i],us[i],D[i],E[i])}
   const bound=floor(F*sum,S);
   if(F*sum<-(1n<<63n)||F*sum>=(1n<<63n))large++;
   if(bound<0n)negative++;
   if((bound+1n)*S<=F*sum||bound*S>F*sum)throw Error("inward grid floor");
   mutants++;
   for(let m=0;m<2**(2*n);m++){let exact=0n;for(let i=0;i<n;i++)exact+=(m>>i&1?U[i]:L[i])*(m>>(i+n)&1?E[i]:D[i]);if(bound*S>exact)throw Error("restored lower exceeds unscaled corner");corners++}
   boxes++;
  }
 }
 return {schema:"cert-dyn-24-scaled-dot-v1",boxes,shifts:[0,12,20],exact_unscaled_corner_checks:corners,restored_numerators_exceed_signed_int64:large,negative_lower_bounds:negative,inward_grid_mutations_rejected:mutants,scope:"directed seed scaling and exact restoration of signed dot; assumes exact linearity of the adjoint in the objective seed"}
}

console.log(JSON.stringify(run(),null,2));
