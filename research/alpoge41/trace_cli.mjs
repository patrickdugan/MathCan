import {readFileSync} from 'node:fs';
import {makeChecker,selfTest} from './trace_checker.mjs';
if(process.argv[2]==='--self-test'){
  console.log(JSON.stringify(selfTest(makeChecker),null,2));
}else{
  const lines=readFileSync(0,'utf8').split(/\r?\n/).filter(x=>x.trim());
  for(const line of lines){
    const x=JSON.parse(line);
    try{console.log(JSON.stringify({id:x.id,ok:true,result:makeChecker().verify(x.terms,x.proof)}));}
    catch(e){console.log(JSON.stringify({id:x.id,ok:false,error:String(e.message)}));process.exitCode=1;}
  }
}
