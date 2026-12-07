function rng(seed){let x=BigInt(seed);return ()=>{x=(6364136223846793005n*x+1442695040888963407n)&((1n<<64n)-1n);return x>>32n}}

function shuffle(a,r){a=a.slice();for(let i=a.length-1;i>0;i--){const j=Number(r()%BigInt(i+1));[a[i],a[j]]=[a[j],a[i]]}return a}

function units(i){const row=Math.floor(i/9),col=i%9;return [row,9+col,18+3*Math.floor(row/3)+Math.floor(col/3)]}

function solve(g,limit=2,random=null){const b=g.slice(),m=Array(27).fill(0);for(let i=0;i<81;i++)if(b[i]){const bit=1<<(b[i]-1);for(const u of units(i)){if(m[u]&bit)return {count:0,first:null};m[u]|=bit}}let count=0,first=null;
function dfs(){if(count>=limit)return;let best=-1,choices=null;for(let i=0;i<81;i++)if(!b[i]){const u=units(i),mask=511&~(m[u[0]]|m[u[1]]|m[u[2]]);const options=[];for(let d=1;d<=9;d++)if(mask&(1<<(d-1)))options.push(d);if(!options.length)return;if(choices===null||options.length<choices.length){best=i;choices=options;if(options.length===1)break}}
if(best<0){count++;if(first===null)first=b.slice();return}const u=units(best);for(const d of random?shuffle(choices,random):choices){const bit=1<<(d-1);b[best]=d;for(const x of u)m[x]|=bit;dfs();for(const x of u)m[x]^=bit;b[best]=0;if(count>=limit)return}}
dfs();return {count,first}}

function validSolution(p,s){if(s.length!==81||p.length!==81||!s.every(x=>x>=1&&x<=9)||!p.every((x,i)=>x===0||x===s[i]))return false;for(let u=0;u<27;u++){const a=s.filter((_,i)=>units(i).includes(u));if(a.length!==9||new Set(a).size!==9)return false}return true}

function canonicalDigits(g){const map=new Map();return g.map(x=>{if(!map.has(x))map.set(x,map.size+1);return map.get(x)}).join("")}

function generate(){const seeds=[2026120701,2026120702,2026120703,2026120704,2026120705,2026120706];const clues=[30,31,32,33,34,35];const roots=[];const seen=new Set();for(let k=0;k<seeds.length;k++){const r=rng(seeds[k]),full=solve(Array(81).fill(0),1,r).first;if(!full)throw Error("generation");const p=full.slice();for(const i of shuffle(Array.from({length:81},(_,i)=>i),r)){if(p.filter(Boolean).length===clues[k])break;const d=p[i];p[i]=0;if(solve(p,2).count!==1)p[i]=d}const check=solve(p,2);if(check.count!==1||!validSolution(p,full)||check.first.join("")!==full.join("")||p.filter(Boolean).length!==clues[k])throw Error("uniqueness/target clues");const key=canonicalDigits(full);if(seen.has(key))throw Error("digit-renaming duplicate");seen.add(key);const cells=p.map((x,i)=>x===0?i:-1).filter(i=>i>=0).slice(0,8);if(cells.length!==8)throw Error("roster");roots.push({id:`fresh-${String(k+1).padStart(2,"0")}`,seed:String(seeds[k]),clues:clues[k],board:p.map(x=>x||".").join(""),solution:full.join(""),cells,unique_solutions:1})}return {schema:"cert-dyn-21-roster-v1",roots,selection:"six fixed generation seeds; independent complete-grid search and greedy uniqueness-preserving clue removal; first eight blank cells in row-major order; no model outputs used",scope:"new deterministic synthetic puzzles; training-set disjointness and symmetry-orbit disjointness are not established"}}

console.log(JSON.stringify(generate(),null,2));
