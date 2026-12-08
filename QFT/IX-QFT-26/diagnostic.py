"""Post-hoc exact cyclic contraction check and diagnostic timing model; no gate change."""
import gzip,json
import numpy as np
import run as R

def diagnostic(c):
 a=c['audit'];v=np.asarray(a['v']);prev=v.var(1);checks=0;max_violation=0.
 for P in (2,4,8,16,32,64):
  q=sum(np.roll(v,-k*(64//P),axis=1) for k in range(P))/P;cur=q.var(1);err=np.max(cur-prev);max_violation=max(max_violation,float(err));assert np.all(cur<=prev+1e-10*np.maximum(1,prev));checks+=cur.size;prev=cur
 z=a['summary'];between=np.asarray(z['between']);within=np.asarray(z['within']);path=a['path_s']/R.AUDIT;jet=a['jet_s']/(R.AUDIT*64);model={}
 for P in (1,2,4,8,16,32,64):
  q=sum(np.roll(v,-k*(64//P),axis=1) for k in range(P))/P;w=q.var(1).mean(0);ratio=(between+within)/(between+w)*(path+jet)/(path+P*jet);model[str(P)]=dict(total_cubic_fraction=float((between[4]+w[4])/(between[4]+within[4])),iid_path_jet_eff=float(ratio[4]),time_variance_fraction=float(w[4]/within[4]))
 return dict(case=c['i'],checks=checks,max_violation=max_violation,model=model,path_s=path,jet_s=jet)
if __name__=='__main__':
 import argparse
 p=argparse.ArgumentParser();p.add_argument('--cases',type=int,nargs='+',default=list(range(4)));args=p.parse_args();print(json.dumps([diagnostic(json.load(gzip.open(R.ROOT/'receipts'/f'case{i}.json.gz','rt'))) for i in args.cases],indent=2))
