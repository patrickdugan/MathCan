function abs(x){return x<0n?-x:x}

function max(xs){return xs.reduce((a,b)=>a>b?a:b,0n)}

function sum(xs){return xs.reduce((a,b)=>a+b,0n)}

function dot(a,b){if(!a.length||a.length!==b.length)throw Error("shape");return sum(a.map((x,i)=>x*b[i]))}

function packedDot(a,b){
  if(!a.length||a.length!==b.length)throw Error("shape");
  const n=BigInt(a.length), m=max([...a,...b].map(abs));
  if(m===0n)return 0n;
  const base=1n<<BigInt((4n*n*m*m).toString(2).length);
  const pack=v=>v.reduceRight((z,x)=>z*base+x+m,0n);
  const middle=(pack(a)*pack([...b].reverse())/base**(n-1n))%base;
  return middle-m*(sum(a)+sum(b))-n*m*m;
}

function residual(a,b){if(!a.length||a.length!==b.length)throw Error("shape");return sum(a.map((x,i)=>(x-b[i])**2n))}

function angle(n,d){
  if(d<=0n||n<0n||n>d)throw Error("angle outside [0,1]");
  // cos Taylor through degree 6 (lower), degree 8 (upper), shared denominator.
  const scale=40320n*d**8n;
  const low=scale-20160n*n**2n*d**6n+1680n*n**4n*d**4n-56n*n**6n*d**2n;
  return [scale+low,scale+low+n**8n,2n*scale];
}

function spectral(A,mu,L){
  const n=A.length;
  if(!n||A.some(r=>r.length!==n)||mu<=0n||L<mu)return false;
  for(let i=0;i<n;i++){
    if(A[i].some((x,j)=>x!==A[j][i]))return false;
    const off=sum(A[i].map((x,j)=>i===j?0n:abs(x)));
    if(A[i][i]-off<mu||A[i][i]+off>L)return false;
  }
  return true;
}

function affine(A,b,c,d,q,R){
  // F(x)=(A*x+b)/d, c and R expressed in integer state units.
  const n=A.length;
  if(!n||d<=0n||q<0n||q>=d||R<0n||b.length!==n||c.length!==n||A.some(r=>r.length!==n))return false;
  if(max(A.map(r=>sum(r.map(abs))))>q)return false;
  const r=max(A.map((row,i)=>abs(dot(row,c)+b[i]-d*c[i])));
  return r<=(d-q)*R;
}

function check(f,c){
  // Instance data are held separately by the evaluator, never supplied by the certificate.
  try{
    switch(f.kind){
      case "dot":return c.value===dot(f.a,f.b)&&c.value===packedDot(f.a,f.b);
      case "residual":return c.upper>=0n&&residual(f.a,f.b)<=c.upper;
      case "angle":{
        const [lo,hi,d]=angle(f.n,f.d);
        return c.d===f.grid&&c.d>0n&&0n<=c.lo&&c.lo<=c.hi&&c.hi<=c.d&&
          c.lo*d<=lo*c.d&&c.hi*d>=hi*c.d&&100n*(c.hi-c.lo)<=c.d;
      }
      case "spectral":return c.mu===f.mu&&c.L===f.L&&spectral(f.A,c.mu,c.L);
      case "affine":return c.q===f.q&&c.R===f.R&&affine(f.A,f.b,f.c,f.d,c.q,c.R);
      default:return false;
    }
  }catch{return false}
}

function run(){
  let state=20261207n;
  const rnd=n=>{state=(1664525n*state+1013904223n)%4294967296n;return state%n};
  const signed=n=>rnd(2n*n+1n)-n;
  const counts={};
  const test=(f,good,bad)=>{
    const c=counts[f.kind]??(counts[f.kind]={accepted:0,rejected:0});
    if(!check(f,good))throw Error("false rejection "+f.kind);
    if(check(f,bad))throw Error("false acceptance "+f.kind);
    c.accepted++;c.rejected++;
  };
  for(let i=0;i<64;i++){
    const a=Array.from({length:1+i%16},()=>signed(1000n));
    const b=a.map(()=>signed(1000n));
    const v=dot(a,b);test({kind:"dot",a,b},{value:v},{value:v+1n});
    const s=residual(a,b);test({kind:"residual",a,b},{upper:s},{upper:s-1n});
    const n=BigInt(i),d=63n,grid=1048576n;
    const [lo,hi,den]=angle(n,d);
    const l=lo*grid/den,h=(hi*grid+den-1n)/den;
    test({kind:"angle",n,d,grid},{lo:l,hi:h,d:grid},{lo:l+1n,hi:h,d:grid});
    const t=signed(20n),u=signed(20n),z=signed(20n);
    const A=[[abs(t)+abs(u)+2n,t,u],[t,abs(t)+abs(z)+2n,z],[u,z,abs(u)+abs(z)+2n]];
    const L=max(A.map(r=>sum(r.map(abs))));
    test({kind:"spectral",A,mu:2n,L},{mu:2n,L},{mu:3n,L});
    const M=[[signed(3n),signed(3n)],[signed(3n),signed(3n)]],c=[signed(10n),signed(10n)];
    const D=10n,q=max(M.map(r=>sum(r.map(abs)))),R=2n;
    const bias=c.map((x,j)=>D*x-dot(M[j],c)+(D-q)*R);
    test({kind:"affine",A:M,b:bias,c,d:D,q,R},{q,R},{q,R:R-1n});
    if(spectral([[1n,2n],[0n,1n]],1n,5n))throw Error("asymmetric");
    if(affine(M,bias,c,D,D,R))throw Error("noncontraction");
  }
  if(check({kind:"angle",n:2n,d:1n,grid:1n},{lo:0n,hi:1n,d:1n}))throw Error("out of domain");
  if(check({kind:"dot",a:[1n],b:[]},{value:0n}))throw Error("shape");
  if(spectral([[0n]],1n,1n))throw Error("singular matrix");
  if(affine([[2n]],[0n],[0n],1n,0n,0n))throw Error("understated q");
  const edges=[[[],[]],[[0n],[0n]],[[1n,-1n],[-1n,1n]],[[2n**100n,-(2n**100n)],[2n**100n,2n**100n]]];
  for(const [a,b] of edges.slice(1))if(dot(a,b)!==packedDot(a,b))throw Error("packed edge");
  return {schema:"cert-num-01-v1",seed:20261207,counts,additional_assertions:135,execution:"JavaScript BigInt finite reference",lean_kernel_checked:false,real_checkpoint_used:false,qpu_seconds:0};
}

console.log(JSON.stringify(run(), null, 2));
