function dot(a,b){return a.reduce((s,x,i)=>s+x*b[i],0n)}

function sum(a){return a.reduce((s,x)=>s+x,0n)}

function mn(a,b){return a<b?a:b}

function mx(a,b){return a>b?a:b}

function fl(n,d){return n>=0n?n/d:-((-n+d-1n)/d)}

function intervalLoss(L,U,D,E,S){return fl(sum(L.map((l,i)=>[l*D[i],l*E[i],U[i]*D[i],U[i]*E[i]].reduce(mn))),S)}

function run(){let seed=20261207n;const rnd=()=>seed=(1664525n*seed+1013904223n)%(1n<<32n);const signed=()=>rnd()%19n-9n;let rms=0,softmax=0,attention=0,boxChecks=0,mutants=0,corners=0;
for(let t=0;t<128;t++){const d=2+t%5,n=3+t%4;const h=Array.from({length:d},signed),w=h.map(signed),v=h.map(signed);
// RMS normalized-vector adjoint t*(w-h*(h dot w)/d).
const forward=v.map((x,i)=>BigInt(d)*x-h[i]*dot(h,v));const backward=w.map((x,i)=>BigInt(d)*x-h[i]*dot(h,w));if(dot(w,forward)!==dot(backward,v))throw Error("RMS adjoint");rms++;
const p=Array.from({length:n},()=>1n+rnd()%9n),Z=sum(p),s=p.map(signed),a=p.map(signed);
const dp=p.map((q,i)=>q*(Z*s[i]-dot(p,s))),bs=p.map((q,i)=>q*(Z*a[i]-dot(p,a)));if(dot(a,dp)!==dot(bs,s)||sum(dp)!==0n||sum(bs)!==0n)throw Error("softmax adjoint");softmax++;
// Attention with normalized mass p/Z; differentiate one query's score
// and value vectors, including the common denominator.
const val=p.map(()=>Array.from({length:d},signed)),dv=val.map(row=>row.map(signed)),q=h.map(signed),dq=h.map(signed),k=val.map(row=>row.map(signed)),dk=k.map(row=>row.map(signed));
const score=k.map((row,i)=>dot(dq,row)+dot(q,dk[i]));
const dprob=p.map((x,i)=>x*(Z*score[i]-dot(p,score)));
const direct=sum(p.map((x,i)=>Z*x*dot(w,dv[i])+dprob[i]*dot(w,val[i])));
const barP=val.map(row=>dot(w,row)),barS=p.map((x,i)=>x*(Z*barP[i]-dot(p,barP))),barQ=q.map((_,j)=>sum(barS.map((x,i)=>x*k[i][j])));
const reverse=dot(barQ,dq)+sum(barS.map((x,i)=>x*dot(q,dk[i])+Z*p[i]*dot(w,dv[i])));
if(direct!==reverse)throw Error("attention adjoint");attention++;
const S=256n,L=Array.from({length:d},signed),U=L.map(x=>x+rnd()%8n),D=L.map(()=>-1n-rnd()%7n),E=L.map(()=>rnd()%8n),lb=intervalLoss(L,U,D,E,S);
let exactMin=null;for(let mask=0;mask<2**(2*d);mask++){const g=L.map((x,i)=>mask>>i&1?U[i]:x),dx=D.map((x,i)=>mask>>(i+d)&1?E[i]:x),q=dot(g,dx);if(lb*S>q)throw Error("interval lower");exactMin=exactMin===null?q:mn(exactMin,q);corners++}
if(exactMin===null||lb!==fl(exactMin,S)||(lb+1n)*S<=exactMin)throw Error("inward floor");boxChecks++;mutants++;
}
return {schema:"cert-dyn-24-adjoint-audit-v1",fixtures:128,exact_rms_adjoint_identities:rms,exact_softmax_adjoint_identities:softmax,exact_attention_adjoint_identities:attention,exact_interval_dot_checks:boxChecks,exhaustive_box_corner_checks:corners,inward_grid_mutations_rejected:mutants,scope:"exact algebraic adjoint and interval dot fixtures; continuous derivative identities and neural backend are separate premises"}}

console.log(JSON.stringify(run(),null,2));
