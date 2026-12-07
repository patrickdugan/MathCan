function fl(a,b){if(b<=0n)throw Error("denominator");return a>=0n?a/b:-((-a+b-1n)/b)}

function ce(a,b){return -fl(-a,b)}

function clip(x,S){return x<0n?0n:x>S?S:x}

function reduce(b,S){let m=0n;while(b>S*(1n<<m))m++;return m}

function coarse(a,b,S){
 let m=reduce(b,S),D=1n<<m,zl=fl(a,D),zu=ce(b,D),tl=S,tu=S,sl=S,su=S,hi;
 for(let j=1n;j<=13n;j++){
  tl=fl(tl*zl,S*j);tu=ce(tu*zu,S*j);
  if(j%2n){sl-=tu;su-=tl}else{sl+=tl;su+=tu}
  if(j===12n)hi=su;
 }
 let lo=clip(sl,S);hi=clip(hi,S);
 for(let i=0n;i<m;i++){lo=fl(lo*lo,S);hi=clip(ce(hi*hi,S),S)}
 return [lo,hi];
}

function exactPartial(n,a,d){
 let fact=1n;for(let j=2n;j<=n;j++)fact*=j;
 const den=fact*d**n;
 let num=0n,f=1n;
 for(let j=0n;j<=n;j++){
  if(j>0n)f*=j;
  const term=(fact/f)*a**j*d**(n-j);
  num+=j%2n?-term:term;
 }
 return [num,den]
}

function oraclePoint(a,S,H){
 const m=reduce(a,S),d=S*(1n<<m);
 const [ln,ld]=exactPartial(33n,a,d),[un,ud]=exactPartial(32n,a,d);
 let lo=clip(fl(ln*H,ld),H),hi=clip(ce(un*H,ud),H);
 for(let j=0n;j<m;j++){lo=fl(lo*lo,H);hi=clip(ce(hi*hi,H),H)}
 return [lo,hi]
}

function run(){
 const H=1n<<80n;let cases=0,strict=0,oracleContained=0,monotoneContained=0,maxWidthRatio=0,totalWidth=0n,totalRefined=0n;
 for(const bits of [20n,22n,24n]){
  const S=1n<<bits;
  for(let i=0n;i<128n;i++){
   const a=i%8n===0n?0n:(i*713n%1024n)*S/64n;
   const b=a+((i*97n)%1024n)*S/1024n;
   const old=coarse(a,b,S),ref=[coarse(b,b,S)[0],coarse(a,a,S)[1]],truth=[oraclePoint(b,S,H)[0],oraclePoint(a,S,H)[1]];
   if(old[0]*H>truth[0]*S||old[1]*H<truth[1]*S)throw Error("coarse oracle containment");oracleContained++;
   if(ref[0]*H>truth[0]*S||ref[1]*H<truth[1]*S)throw Error("refined oracle containment");monotoneContained++;
   const w=old[1]-old[0],v=ref[1]-ref[0];if(v<w)strict++;
   if(v>0n)maxWidthRatio=Math.max(maxWidthRatio,Number(w)/Number(v));
   totalWidth+=w*(1n<<(24n-bits));totalRefined+=v*(1n<<(24n-bits));cases++;
  }
 }
 return {schema:"cert-dyn-06-exp-audit-v1",cases,coarse_oracle_contained:oracleContained,monotone_oracle_contained:monotoneContained,strict_width_improvements:strict,aggregate_width_ratio:Number(totalWidth)/Number(totalRefined),max_width_ratio:maxWidthRatio,scope:"exact integer finite oracle comparison; high-precision rational alternating Taylor degree 32/33 at interval endpoints"};
}

console.log(JSON.stringify(run(),null,2));
