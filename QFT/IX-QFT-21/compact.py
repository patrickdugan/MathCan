"""Portable replay ledger. Times rounded to microseconds; kernel values regenerated from seeds."""
import argparse,base64,gzip,hashlib,json,zlib
from pathlib import Path
import numpy as np
import run as R

def pack(x):return base64.b64encode(zlib.compress(np.rint(np.asarray(x)*1e6).astype('<u4').tobytes(),9)).decode()
def unpack(x):return np.frombuffer(zlib.decompress(base64.b64decode(x)),dtype='<u4').astype(float)/1e6

def make(raw):
    r=json.load(gzip.open(raw,'rt'));out=dict(parent=R.PARENT,sha256=hashlib.sha256(raw.read_bytes()).hexdigest(),reps=r['reps'],complete=r['complete'],advance=r.get('advance'),cases=[])
    for c in r['cases']:
        cal=c['fit']['allocation'];rows=c['fit']['rows'];times=[x['s'] for k in ('full','local','residual') for x in rows[k]]+[c['fit']['opt_s']]+[row[a]['s'] for h in c['cohorts'] for row in h['rows'] for a in R.ARMS]
        out['cases'].append(dict(i=c['index'],m=[cal[a]['m'] for a in R.ARMS],fit=[cal[a]['fit_s'] for a in R.ARMS],times=pack(times),eff=[h['summary']['vs'][b]['eff'] for h in c['cohorts'] for b in R.ARMS[:2]],cost=[h['summary']['vs'][b]['cost_ratio'] for h in c['cohorts'] for b in R.ARMS[:2]],boot=c['bootstrap'],trace=c['audit_summary']['trace_fraction'],tail=c['max_test_residual'],speed=c['same128_speedup']))
    return out

def replay(ledger,raw=None,ids=None):
    n=ledger['reps'];assert ledger['parent']==R.PARENT;errors=[]
    archived={c['index']:c for c in raw['cases']} if raw else {}
    for c in ledger['cases']:
        i=c['i'];case=R.CASES[i]
        if ids is not None and i not in ids:continue
        ts=unpack(c['times']);assert len(ts)==19+6*n;fit={'full':[],'local':[],'residual':[]};j=0
        for name,sizes in [('full',(16,32,64,128)*3),('local',(128,)*3),('residual',(4,)*3)]:
            for m in sizes:fit[name].append(dict(m=m,s=ts[j]));j+=1
        cal=R.choose(fit,n);opt=ts[j];j+=1
        for q in cal.values():q['fit_s']+=opt;q['pred_s']+=opt/n
        assert [cal[a]['m'] for a in R.ARMS]==c['m'];assert np.allclose([cal[a]['fit_s'] for a in R.ARMS],c['fit'],rtol=2e-4,atol=2e-6)
        co=[];tail=[]
        for h in range(2):
            rr=[]
            for k in range(n):
                row={}
                for a in R.ARMS:
                    if raw:p=dict(archived[i]['cohorts'][h]['rows'][k][a])
                    else:p=R.panel(case,a,cal[a],R.seed(i,2+h,k*100+16*R.ARMS.index(a)))
                    p['s']=ts[j];j+=1;row[a]=p
                    if a=='w5r4':tail.extend(p['residual']['max_abs'])
                rr.append(row)
            co.append(rr)
        got=[R.metrics(h,cal)['vs'] for h in co];eff=[x[b]['eff'] for x in got for b in R.ARMS[:2]];cost=[x[b]['cost_ratio'] for x in got for b in R.ARMS[:2]];boot=R.bootstrap(co,cal,R.seed(i,5,0));audit=archived[i]['audit'] if raw else [R.measure(case,64,R.seed(i,4,k),2,True) for k in range(4)];trace=R.audit_summary(audit)['trace_fraction']
        for a,b in [(eff,c['eff']),(cost,c['cost']),(max(tail),c['tail']),(trace,c['trace'])]+[(boot[a]['ci'],c['boot'][a]['ci']) for a in R.ARMS[:2]]+[(boot[a]['eff'],c['boot'][a]['eff']) for a in R.ARMS[:2]]:
            assert np.allclose(a,b,rtol=2e-4,atol=2e-6),(i,a,b);errors.append(float(np.max(np.abs(np.asarray(a)-b))))
        print('compact replay',i,'pass',flush=True)
    return dict(comparisons=len(errors),max_abs_error=max(errors,default=0),mode='archived_values' if raw else 'regenerated_values')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('action',choices=['make','replay']);p.add_argument('--raw',type=Path);p.add_argument('--ledger',type=Path,default=R.ROOT/'receipts/compact.json');p.add_argument('--cases',type=int,nargs='+');a=p.parse_args()
    if a.action=='make':a.ledger.write_text(json.dumps(make(a.raw),separators=(',',':'))+'\n')
    else:print(json.dumps(replay(json.loads(a.ledger.read_text()),json.load(gzip.open(a.raw,'rt')) if a.raw else None,a.cases),sort_keys=True))
