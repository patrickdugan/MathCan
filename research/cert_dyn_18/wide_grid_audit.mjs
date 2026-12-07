function ceil(a,b){if(a<0n||b<=0n)throw Error("ceil domain");return (a+b-1n)/b}

function floorSigned(a,b){if(b<=0n)throw Error("division domain");return a>=0n?a/b:-ceil(-a,b)}

function min(a,b){return a<b?a:b}

function max(a,b){return a>b?a:b}

function product(a,b,k){const B=1n<<k,S=B*B;if(a<0n||a>S||b<0n||b>S)throw Error("product domain");const ah=a/B,al=a%B,bh=b/B,bl=b%B;const cross=ah*bl+al*bh,low=al*bl;const rest=(cross%B)*B+low;const q=ah*bh+cross/B+rest/S;return [q,q+(rest%S?1n:0n)]}

function reduce(b,S){let m=0n;while(b>S*(1n<<m))m++;return m}

function expGrid(a,b,k){const S=1n<<(2n*k),m=reduce(b,S),z0=a/(1n<<m),z1=ceil(b,1n<<m);let tl=S,tu=S,sl=S,su=S,U;
 for(let j=1n;j<=17n;j++){tl=product(tl,z0,k)[0]/j;tu=ceil(product(tu,z1,k)[1],j);if(j%2n){sl-=tu;su-=tl}else{sl+=tl;su+=tu}if(j===16n)U=su}
 let l=max(0n,min(S,sl)),u=max(0n,min(S,U));for(let i=0n;i<m;i++){l=product(l,l,k)[0];u=min(S,product(u,u,k)[1])}return [l,u]
}

function exactPartial(n,a,d){let fact=1n;for(let j=2n;j<=n;j++)fact*=j;let f=1n,num=0n;for(let j=0n;j<=n;j++){if(j)f*=j;const term=(fact/f)*a**j*d**(n-j);num+=j%2n?-term:term}return [num,fact*d**n]}

function oracle(a,S,H){const m=reduce(a,S),d=S*(1n<<m);const [ln,ld]=exactPartial(35n,a,d),[un,ud]=exactPartial(34n,a,d);let l=max(0n,min(H,ln*H/ld)),u=max(0n,min(H,ceil(un*H,ud)));for(let i=0n;i<m;i++){l=l*l/H;u=min(H,ceil(u*u,H))}return [l,u]}

function run(){let seed=20261207n;const rng=()=>seed=(6364136223846793005n*seed+1442695040888963407n)%(1n<<64n);let products=0,overflow=0,exps=0,regrid=0,invalid=0,summary=[];
for(const k of [15n,17n,18n,19n]){const S=1n<<(2n*k),H=1n<<90n;let widths=0n;
 for(let i=0;i<128;i++){const a=rng()%(S+1n),b=rng()%(S+1n),p=product(a,b,k);if(p[0]!==a*b/S||p[1]!==ceil(a*b,S))throw Error("product mismatch");if(a*b>=1n<<63n)overflow++;products++;
 const x=rng()%(24n*S),y=x+rng()%(S/8n+1n);const l=expGrid(y,y,k)[0],u=expGrid(x,x,k)[1],ol=oracle(y,S,H)[0],ou=oracle(x,S,H)[1];if(l*H>ol*S||u*H<ou*S||l>u)throw Error("exp enclosure");exps++;widths+=expGrid(x,x,k)[1]-expGrid(x,x,k)[0];
 const F=1n<<(2n*k-30n),v=rng()%(100n*S)-50n*S,L=floorSigned(v,F),U=-floorSigned(-v,F);if(!(L*F<=v&&v<=U*F))throw Error("regrid");if((L+1n)*F<=v||(U-1n)*F>=v)throw Error("inward regrid accepted");regrid++;invalid+=2;
 }summary.push({bits:Number(2n*k),average_point_exp_width_grid:Number(widths)/128})
}return {schema:"cert-dyn-18-wide-grid-v1",exact_split_products:products,products_exceeding_signed_int64:overflow,exact_exponential_interval_oracle_checks:exps,exact_signed_regrid_checks:regrid,inward_regrid_mutations_rejected:invalid,per_precision:summary,scope:"integer arithmetic and higher-precision rational alternating-series reference; no native claim from synthetic arithmetic"}}

console.log(JSON.stringify(run(),null,2));
