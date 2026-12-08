function decode(bits){if(!Number.isInteger(bits)||bits<0||bits>0xffffffff)throw Error("bits");const e=(bits>>>23)&255,f=bits&0x7fffff;if(e===255)throw Error("nonfinite");const a=e===0?BigInt(f):BigInt((1<<23)+f)<<BigInt(e-1);return bits>>>31?-a:a}

function down(n){const k=BigInt(Math.max(0,n.toString(2).length-24));return (n>>k)<<k}

function up(n){const k=BigInt(Math.max(0,n.toString(2).length-24)),d=1n<<k;return ((n+d-1n)>>k)<<k}

function floorFP(n){return n>=0n?down(n):-up(-n)}

function ceilFP(n){return n>=0n?up(n):-down(-n)}

function round(n){const a=n<0n?-n:n,k=BigInt(Math.max(0,a.toString(2).length-24)),d=1n<<k;let q=a/d;const r=a%d;if(2n*r>d||(2n*r===d&&(q&1n)))q++;const v=q*d;if(v>decode(0x7f7fffff))throw Error("overflow");return n<0n?-v:v}

function refFloorBits(a){if(a<0n||a>decode(0x7f7fffff))throw Error("oracle domain");let l=0,h=0x7f7fffff;while(l<h){const m=l+Math.ceil((h-l)/2);if(decode(m)<=a)l=m;else h=m-1}return l}

function refDirected(n,upper){const a=n<0n?-n:n,b=refFloorBits(a);let y=decode(b);if(y<a&&upper===(n>=0n))y=decode(b+1);return n<0n?-y:y}

function refRound(n){const a=n<0n?-n:n,b=refFloorBits(a),l=decode(b);if(l===a)return n;const h=decode(b+1);const y=a-l<h-a?l:a-l>h-a?h:b%2===0?l:h;return n<0n?-y:y}

function gridFloor(n,d){return n>=0n?n/d:-((-n+d-1n)/d)}

function run(){
 let seed=20261208n;const next=()=>{seed=(6364136223846793005n*seed+1442695040888963407n)&((1n<<64n)-1n);return Number(seed>>32n)>>>0};
 const U=1n<<119n,radii=[1n,8n,32n,128n];
 const controls=[[0x3f800000,0x33800000],[0xbf800000,0xb3800000],[0x3f800000,0xbf800000],[1,0x80000001],[0x800000,0x807fffff],[0x3fffffff,0x33800000],[0x40000000,0xb3800000],[0x3f7fffff,0x33000000]];
 const fixtures=controls.slice();
 for(let k=0;k<248;k++){const mk=()=>{const r=next(),e=[0,1,90,97,100,110,119,123,126,127,128,129][next()%12];return ((r&0x807fffff)|(e<<23))>>>0};fixtures.push([mk(),mk()])}
 let endpoints=0,rounds=0,containments=0,nesting=0,gridNesting=0,witnesses=0;
 for(const [ab,bb] of fixtures){
  const a=decode(ab),b=decode(bb);let prev=null;
  for(const r of radii){
   const d=r*U,al=ceilFP(a-d),au=floorFP(a+d),bl=ceilFP(b-d),bu=floorFP(b+d);
   const tests=[[a-d,true,al],[a+d,false,au],[b-d,true,bl],[b+d,false,bu]];
   for(const [v,upper,x] of tests){if(x!==refDirected(v,upper))throw Error("directed parity");endpoints++}
   if(!(a-d<=al&&al<=a&&a<=au&&au<=a+d&&b-d<=bl&&bl<=b&&b<=bu&&bu<=b+d))throw Error("feasible extrema");
   const l=round(al+bl),h=round(au+bu);if(l!==refRound(al+bl)||h!==refRound(au+bu))throw Error("round parity");rounds+=2;
   if(l>h)throw Error("range");witnesses+=2;
   const gl=gridFloor(l,U),gh=-gridFloor(-h,U);
   for(const x of [al,a,au])for(const y of [bl,b,bu]){const z=refRound(x+y);if(z<l||z>h||z<gl*U||z>gh*U)throw Error("containment");containments++}
   if(prev){if(l>prev.l||h<prev.h)throw Error("exact nesting");nesting++;if(gl>prev.gl||gh<prev.gh)throw Error("grid nesting");gridNesting++}
   prev={l,h,gl,gh};
  }
 }
 return {schema:"cert-dyn-29-exact-ladder-audit-v1",fixtures:fixtures.length,radii_grid:radii.map(Number),directed_endpoint_oracle_checks:endpoints,rounded_extremum_oracle_checks:rounds,feasible_endpoint_witnesses:witnesses,feasible_sample_containment_checks:containments,exact_nested_images:nesting,outward_grid_nested_images:gridNesting,scope:"finite binary32 operand lattice; synthetic exact integer arithmetic, independent ordered-bit search; no neural certificate claim"};
}

console.log(JSON.stringify(run(),null,2));
