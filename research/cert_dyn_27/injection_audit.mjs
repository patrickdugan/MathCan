function decode(b){if(!Number.isInteger(b)||b<0||b>0xffffffff)throw Error("bits");const e=(b>>>23)&255,f=b&0x7fffff;if(e===255)throw Error("nonfinite");const x=e===0?BigInt(f):BigInt((1<<23)+f)<<BigInt(e-1);return b>>>31?-x:x}

function rn(n){const s=n<0n?-1n:1n,a=n*s,k=Math.max(0,a.toString(2).length-24),d=1n<<BigInt(k);let q=a/d,r=a%d;if(2n*r>d||(2n*r===d&&(q&1n)))q++;const y=q*d;if(y>decode(0x7f7fffff))throw Error("overflow");return s*y}

function oracle(n){const s=n<0n?-1n:1n,a=n*s;if(a>decode(0x7f7fffff))throw Error("oracle domain");let lo=0,hi=0x7f7fffff;while(lo<hi){const m=lo+Math.ceil((hi-lo)/2);if(decode(m)<=a)lo=m;else hi=m-1}const x=decode(lo);if(x===a)return s*x;const y=decode(lo+1),d=a-x,e=y-a;return s*(d<e?x:e<d?y:lo%2===0?x:y)}

function floor(n,d){return n>=0n?n/d:-((-n+d-1n)/d)}

function gridbox(l,u){const d=1n<<119n;return [floor(l,d),-floor(-u,d)]}

function contains(b,x){const d=1n<<119n;return b[0]*d<=x&&x<=b[1]*d}

function run(){
 let seed=20261208n;const next=()=>{seed=(6364136223846793005n*seed+1442695040888963407n)&((1n<<64n)-1n);return Number(seed>>32n)>>>0};
 let sums=0,ties=0,realChecks=0,roundedChecks=0,mutants=0;
 for(let i=0;i<512;i++){
  const a=decode((next()&0xfeffffff)>>>0),b=decode((next()&0xfeffffff)>>>0),n=a+b;
  if(n>decode(0x7f7fffff)||n< -decode(0x7f7fffff))continue;
  if(rn(n)!==oracle(n))throw Error("sum parity");sums++;
 }
 for(const b of [0,1,2,0x7ffffe,0x7fffff,0x800000,0xffffff,0x3f7fffff,0x3f800000,0x3f800001,0x40000000,0x7f7ffffe]){
  const a=decode(b),c=decode(b+1);if((a+c)%2n)continue;
  const m=(a+c)/2n;for(const s of [-1n,1n]){if(rn(s*m)!==oracle(s*m))throw Error("tie parity");ties++}
 }
 const U=1n<<119n;
 for(let i=0;i<128;i++){
  const a=decode(((next()&0x807fffff)|0x3f000000)>>>0),b=decode(((next()&0x807fffff)|0x40000000)>>>0),n=a+b;
  for(const r of [0n,1n,2n,4n,8n,16n]){
   const rad=2n*r*U,l=n-rad,u=n+rad,real=gridbox(l,u),rounded=gridbox(rn(l),rn(u));
   for(const f of [-1n,0n,1n])for(const g of [-1n,0n,1n]){
    const x=n+(f+g)*r*U;if(!contains(real,x)||!contains(rounded,oracle(x)))throw Error("bridge");realChecks++;roundedChecks++;
   }
   if(contains([real[0]+1n,real[1]],l)||contains([real[0],real[1]-1n],u))throw Error("inward mutation accepted");mutants+=2;
  }
 }
 let nonfinite=0;for(const b of [0x7f800000,0xff800000,0x7fc00000]){try{decode(b)}catch(e){nonfinite++}}if(nonfinite!==3)throw Error("nonfinite accepted");
 let overflow=0;try{rn(decode(0x7f7fffff)+(1n<<252n))}catch(e){overflow++}if(overflow!==1)throw Error("overflow accepted");
 return {schema:"cert-dyn-27-injection-audit-v1",exact_finite_sum_rounding_checks:sums,nearest_even_tie_checks:ties,real_region_checks:realChecks,rounded_region_checks:roundedChecks,inward_grid_mutations_rejected:mutants,nonfinite_rejected:nonfinite,overflow_rejected:overflow,scope:"exact finite binary32 dyadic sums, ideal-real region endpoints and monotone RN-even image endpoints; independent ordered-bit nearest-neighbor oracle"}
}

console.log(JSON.stringify(run(),null,2));
