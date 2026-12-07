import fs from 'node:fs';
import {createHash} from 'node:crypto';
const S=10n**20n;
function max(a,b){return a>b?a:b}

function decimal(s,upper){
 const m=/^(\d+)(?:\.(\d+))?(?:e([+-]?\d+))?$/i.exec(s);
 if(!m)throw Error("invalid nonnegative decimal: "+s);
 const frac=m[2]||"",e=Number(m[3]||0)-frac.length+20;
 if(!Number.isSafeInteger(e)||Math.abs(e)>200)throw Error("decimal exponent");
 const n=BigInt(m[1]+frac);
 if(e>=0)return n*10n**BigInt(e);
 const d=10n**BigInt(-e);return (n+(upper?d-1n:0n))/d;
}

function sqrt(n){
 if(n<0n)throw Error("negative square root");
 if(n<2n)return n;
 let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}
}

function ceilSqrt(n){const x=sqrt(n);return x*x===n?x:x+1n}

function cert(r,e){
 const L=decimal(r.r2[0],false),U=decimal(r.r2[1],true),m=decimal(e.mass[0],false),M=decimal(e.mass[1],true),t=decimal(r.delta_upper,true);
 if(L<=0n||L>U||m>M||m>U||t>S)throw Error("invalid ledger");
 const al=sqrt(m*S),au=ceilSqrt(M*S),bl=sqrt(max(0n,L-M)*S),bu=ceilSqrt((U-m)*S);
 const num=S*(S+L)-t*t;
 const d=num>0n?num/(2n*S):0n;
 if(d===0n||U*S<d*d)throw Error("unresolved positive correlation");
 const g=ceilSqrt(U*S-d*d);
 const X=max(0n,(al*d-bu*g)/U),Y=max(0n,(bl*d-au*g)/U);
 const lower=X*X,upper=S*S-Y*Y;
 if(lower>upper)throw Error("inconsistent box");
 // Independently check every integer inequality consumed by the formal bridge.
 if(!(al*al<=m*S&&M*S<=au*au&&
 (bl===0n||bl*bl<=(L-M)*S)&& (U-m)*S<=bu*bu&&
 2n*d*S<=S*(S+L)-t*t&&U*S-d*d<=g*g&&
 (X===0n||X*U<=al*d-bu*g)&&(Y===0n||Y*U<=bl*d-au*g)))throw Error("witness check failed");
 const radiusNum=upper-lower,pass=100n*radiusNum<=S*S;
 const archived=e.bounds.angular.passes;
 return {case:r.case,mode:r.mode,domain:e.domain,id:e.id,intermediate:e.intermediate,archived,pass,
   ledger:Object.fromEntries(Object.entries({L,U,m,M,t,al,au,bl,bu,d,g,X,Y}).map(([k,v])=>[k,v.toString()])),
   box_numerators:[lower.toString(),upper.toString()],box_denominator:(S*S).toString(),radius: Number(radiusNum)/Number(2n*S*S)};
}

function replay(j){
 const rows=[];let structural=0;
 for(const r of j.runs)for(const e of r.events){
  if(e.structural_probability!==null){structural++;continue}
  rows.push(cert(r,e));
 }
 if(rows.length!==192||structural!==48)throw Error("receipt shape");
 const gains=rows.filter(x=>x.pass&&!x.archived),losses=rows.filter(x=>!x.pass&&x.archived);
 const chosen=rows.filter(x=>x.intermediate&&x.archived);
 return {source_commit:"2939ef3c3392ba5db078f71aa1833b4d3dad0b28",source_blob:"3237c4fbee2704c0790f3dc1e981f63d214532a9",source_sha256:"4cc919caa84ee040ed0c6b853bcfb7a090fcf51069f7ccb02ba0967a6971cfab",grid:S.toString(),nonstructural:rows.length,structural_excluded:structural,passes:rows.filter(x=>x.pass).length,archive_passes:rows.filter(x=>x.archived).length,intermediate:rows.filter(x=>x.intermediate).length,intermediate_passes:rows.filter(x=>x.intermediate&&x.pass).length,gains:gains.map(x=>[x.case,x.mode,x.domain,x.id]),losses:losses.map(x=>[x.case,x.mode,x.domain,x.id]),selected:chosen};
}
const raw=fs.readFileSync(process.argv[2]);
if(createHash('sha256').update(raw).digest('hex')!=='4cc919caa84ee040ed0c6b853bcfb7a090fcf51069f7ccb02ba0967a6971cfab')throw Error('source SHA256 mismatch');
console.log(JSON.stringify(replay(JSON.parse(raw.toString('utf8'))),null,2));
