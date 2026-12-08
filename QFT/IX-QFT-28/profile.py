"""Post-hoc microbenchmark: precomputed packed shear indices and shift-only draw diagnostic.
No substitution into IX-QFT-28 frozen tests. Shift-only is a different RQMC law.
"""
import time,json,itertools
import numpy as np
import run as R
from numba import njit
S=R.S;E=R.E;D=S.D;W=S.W;C=S.C;NT=S.NT;L=S.LUT
EDGES=sorted(set([(W+i,i) for i in range(W)]+[(i,W+j) for i in range(W) for j in range(max(0,i-1),min(W,i+2))]))
EDGE_ID=np.full((D,D),-1,np.int64)
TRIPLE=np.empty((len(EDGES),4),np.int64);DOUBLE=np.empty((len(EDGES),D-1,3),np.int64);SINGLE=np.empty((len(EDGES),(D-1)*D//2,2),np.int64)
for e,(s,r) in enumerate(EDGES):
 EDGE_ID[s,r]=e;TRIPLE[e]=[L[s,s,s],L[s,s,r],L[s,r,r],L[r,r,r]]
 DOUBLE[e]=[[L[s,s,i],L[s,r,i],L[r,r,i]] for i in range(D) if i!=s]
 SINGLE[e]=[[L[s,i,j],L[r,i,j]] for i in range(D) if i!=s for j in range(i,D) if j!=s]
@njit(cache=True)
def edge(g,H,U,s,r,c):
 e=EDGE_ID[s,r];assert e>=0;c2=c*c;c3=c2*c;a,b,d,f=TRIPLE[e]
 for o in range(2):U[a,o]+=3*c*U[b,o]+3*c2*U[d,o]+c3*U[f,o]
 for j in range(D-1):
  a,b,d=DOUBLE[e,j]
  for o in range(2):U[a,o]+=2*c*U[b,o]+c2*U[d,o]
 for j in range((D-1)*D//2):
  a,b=SINGLE[e,j]
  for o in range(2):U[a,o]+=c*U[b,o]
 for i in range(D):
  for o in range(2):H[s,i,o]+=c*H[r,i,o]
 for i in range(D):
  for o in range(2):H[i,s,o]+=c*H[i,r,o]
 for o in range(2):g[s,o]+=c*g[r,o]
@njit(cache=True)
def kick(g,H,U,x,h,l,J):
 for s in range(W):
  edge(g,H,U,s,W+s,h*(-1-3*l*x[s]**2))
  if s>0:edge(g,H,U,s,W+s-1,-h*J)
  if s<W-1:edge(g,H,U,s,W+s+1,-h*J)
 for s in range(W):
  b=-6*h*l*x[s];c=-6*h*l;r=W+s
  for o in range(2):
   H[s,s,o]+=b*g[r,o]
   for i in range(D):
    z=b*H[i,r,o]
    if i==s:z=3*z+c*g[r,o]
    U[L[s,s,i],o]+=z
@njit(cache=True)
def sweep(X,pf,h,t,l,J):
 steps=len(X)-1;j=X.shape[1]//2;lo=j-C;stride=steps//256
 assert stride>0 and steps%256==0 and X.shape[1]>=W
 U=np.zeros((NT,2));g=np.zeros((D,2));H=np.zeros((D,D,2));g[C,0]=1;g[W+C,1]=1
 out=np.zeros((128,7));der=np.zeros((128,5,3,2));kick(g,H,U,X[-1,lo:lo+W],h/2,l,J)
 for k in range(steps-1,-1,-1):
  for i in range(W):edge(g,H,U,W+i,i,h)
  if k%stride==0 and (k//stride)%2==1:
   idx=(k//stride-1)//2
   for a in range(5):
    r=W+1+a;d=der[idx,a]
    for o in range(2):d[0,o]=g[r,o];d[1,o]=H[r,r,o];d[2,o]=U[L[r,r,r],o]
    out[idx]+=t*l/8*X[k,lo+1+a]*S.third_obs(X[-1,j],pf[j],d)
  if k>0:kick(g,H,U,X[k,lo:lo+W],h,l,J)
 return out[:64]+out[::-1][:64],der

def profile():
 st=time.perf_counter();case=R.CASES[0];x,p,u=E.draw(case[0],2,R.seed(0,7,0));X,pf,h=E.path(x[0],p[0],case[3],E.DT,case[1],case[2]);S.sweep(X,pf,h,case[3],case[1],case[2],True);sweep(X,pf,h,case[3],case[1],case[2]);warm=time.perf_counter()-st;cases=[]
 for i,case in enumerate(R.CASES):
  n,l,J,t=case;rows=[];x,p,u=E.draw(n,8,R.seed(i,7,1))
  for k in range(8):
   X,pf,h=E.path(x[k],p[k],t,E.DT,l,J);v={};times={}
   for a in (('old','new') if k%2==0 else ('new','old')):
    st=time.perf_counter();v[a]=S.sweep(X,pf,h,t,l,J,True) if a=='old' else sweep(X,pf,h,t,l,J);times[a]=time.perf_counter()-st
   err=max(float(np.abs(a-b).max()) for a,b in zip(v['old'],v['new']));assert err<1e-9;rows.append(dict(root=k,times=times,error=err))
  draw=[]
  for m in (32,64,128):
   d=1+2*n+1;st=time.perf_counter();base=(R.qmc.Sobol(d,scramble=False,bits=30).random_base2(int(np.log2(m)))*R.B).astype(np.int64);setup=time.perf_counter()-st
   for k in range(5):
    s=R.seed(i,8,m*10+k);st=time.perf_counter();eng=R.qmc.Sobol(d,scramble=True,bits=30,seed=s);init=time.perf_counter()-st;st=time.perf_counter();z=(eng.random_base2(int(np.log2(m)))*R.B).astype(np.int64);gen=time.perf_counter()-st;st=time.perf_counter();R.decode(n,z);dec=time.perf_counter()-st;st=time.perf_counter();shift=np.random.default_rng(s).integers(0,R.B,size=d,dtype=np.int64);q=base^shift;shift_s=time.perf_counter()-st;assert np.all((q>=0)&(q<R.B));draw.append(dict(m=m,seed=s,setup=setup,init=init,gen=gen,decode=dec,shift=shift_s))
  cases.append(dict(i=i,case=case,rows=rows,draw=draw))
 out=dict(parent=R.PARENT,warm=warm,edge_bytes=sum(a.nbytes for a in (EDGE_ID,TRIPLE,DOUBLE,SINGLE)),cases=cases);(R.ROOT/'receipts/profile.json').write_text(json.dumps(out,indent=2)+'\n');return out
if __name__=='__main__':
 print(json.dumps(profile(),separators=(',',':')))
