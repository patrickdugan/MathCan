import fs from 'node:fs';
function check(v,S){
 const {L,U,m,M,t,al,au,bl,bu,d,g,X,Y}=v;
 return Object.values(v).every(x=>x>=0n)&&0n<L&&L<=U&&m<=M&&m<=U&&
 al*al<=m*S&&M*S<=au*au&&bl*bl<=(L-M)*S&&(U-m)*S<=bu*bu&&
 2n*d*S<=S*(S+L)-t*t&&U*S-d*d<=g*g&&X*U<=al*d-bu*g&&Y*U<=bl*d-au*g&&
 X*X+Y*Y<=S*S&&100n*(S*S-X*X-Y*Y)<=S*S;
}
function test(data){
 const S=BigInt(data.grid);let valid=0,invalid=0;
 for(const row of data.selected){
  const v=Object.fromEntries(Object.entries(row.ledger).map(([k,x])=>[k,BigInt(x)]));
  if(!check(v,S))throw Error("valid witness rejected");
  valid++;
  for(const [k,delta] of [["al",1n],["au",-1n],["bl",1n],["bu",-1n],["d",1n],["g",-1n],["X",1n],["Y",1n]]){
   if(check({...v,[k]:v[k]+delta},S))throw Error("accepted invalid "+row.case+" "+row.id+" "+k);
   invalid++;
  }
 }
 return {valid,invalid,scope:"selected positive-branch ledger witness inequalities; source binding separate"};
}
console.log(JSON.stringify(test(JSON.parse(fs.readFileSync(new URL('./ix28_receipt.json',import.meta.url),'utf8'))),null,2));
