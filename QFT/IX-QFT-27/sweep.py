"""Sparse third-order pullback along the inherited full trajectory, binary64."""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import sys, hashlib, importlib.util,itertools
from pathlib import Path
import numpy as np
from numba import njit
ROOT=Path(__file__).resolve().parent
PARENT='440c7c6ee0979805b205d104ca25d01e38c397ec'
PINS={'IX-QFT-06/gym.py':'463b2b7821465d4db94889fa58478d1b29d216a1','IX-QFT-19/run.py':'013d91cc92088a931f0a94ef19c356e485ad95f3'}
for p,h in PINS.items():
 b=(ROOT.parent/p).read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h or (p.endswith('19/run.py') and hashlib.sha256(b).hexdigest()=='c8a01d10211467144c4b31ed23cfbc2b84fe25a46c1109738fd087d140736e95'),p
p=ROOT.parent/'IX-QFT-19/run.py';spec=importlib.util.spec_from_file_location('ix19',p);E=importlib.util.module_from_spec(spec);sys.modules['ix19']=E;spec.loader.exec_module(E)
from gym import kick as forward_kick
D=14; W=7; C=3
LUT=np.empty((D,D,D),dtype=np.int64)
for k,(a,b,c) in enumerate(itertools.combinations_with_replacement(range(D),3)):
 for i,j,h in set(itertools.permutations((a,b,c))):LUT[i,j,h]=k
NT=k+1
@njit(cache=True)
def dense_edge(T,s,r,c):
 for i in range(D):
  for j in range(D):
   for o in range(2):T[s,i,j,o]+=c*T[r,i,j,o]
 for i in range(D):
  for j in range(D):
   for o in range(2):T[i,s,j,o]+=c*T[i,r,j,o]
 for i in range(D):
  for j in range(D):
   for o in range(2):T[i,j,s,o]+=c*T[i,j,r,o]
@njit(cache=True)
def packed_edge(T,s,r,c):
 c2=c*c;c3=c2*c
 for o in range(2):T[LUT[s,s,s],o]+=3*c*T[LUT[s,s,r],o]+3*c2*T[LUT[s,r,r],o]+c3*T[LUT[r,r,r],o]
 for i in range(D):
  if i!=s:
   for o in range(2):T[LUT[s,s,i],o]+=2*c*T[LUT[s,r,i],o]+c2*T[LUT[r,r,i],o]
 for i in range(D):
  if i==s:continue
  for j in range(i,D):
   if j==s:continue
   for o in range(2):T[LUT[s,i,j],o]+=c*T[LUT[r,i,j],o]
@njit(cache=True)
def edge(g,H,T,U,s,r,c,packed):
 if packed:packed_edge(U,s,r,c)
 else:dense_edge(T,s,r,c)
 for i in range(D):
  for o in range(2):H[s,i,o]+=c*H[r,i,o]
 for i in range(D):
  for o in range(2):H[i,s,o]+=c*H[i,r,o]
 for o in range(2):g[s,o]+=c*g[r,o]
@njit(cache=True)
def kick(g,H,T,U,x,h,l,J,packed):
 for s in range(W):
  edge(g,H,T,U,s,W+s,h*(-1-3*l*x[s]**2),packed)
  if s>0:edge(g,H,T,U,s,W+s-1,-h*J,packed)
  if s<W-1:edge(g,H,T,U,s,W+s+1,-h*J,packed)
 # H[i,W+s] after linear pullback is J^T H_old[:,W+s].
 for s in range(W):
  b=-6*h*l*x[s];c=-6*h*l;r=W+s
  for o in range(2):
   H[s,s,o]+=b*g[r,o]
   for i in range(D):
    z=b*H[i,r,o]
    if i==s:z=3*z+c*g[r,o]
    if packed:U[LUT[s,s,i],o]+=z
    else:
     T[s,s,i,o]+=z
     if i!=s:T[s,i,s,o]+=z;T[i,s,s,o]+=z
@njit(cache=True)
def third_obs(x,p,d):
 a,b,c=d[0,0],d[1,0],d[2,0];u,v,w=d[0,1],d[1,1],d[2,1]
 return np.array([c/2,w/2,(2*x*c+6*a*b)/4,(2*p*w+6*u*v)/4,(3*p*p*w+18*p*u*v+6*u**3)/8,-np.sin(x)*c-3*np.cos(x)*a*b+np.sin(x)*a**3,np.cos(x)*c-3*np.sin(x)*a*b-np.cos(x)*a**3])
@njit(cache=True)
def sweep(X,pf,h,t,l,J,packed):
 steps=len(X)-1;j=X.shape[1]//2;lo=j-C;stride=steps//256
 assert stride>0 and steps%256==0 and X.shape[1]>=W
 T=np.zeros((1,1,1,2)) if packed else np.zeros((D,D,D,2))
 U=np.zeros((NT,2)) if packed else np.zeros((1,2))
 g=np.zeros((D,2));H=np.zeros((D,D,2));g[C,0]=1;g[W+C,1]=1
 out=np.zeros((128,7));der=np.zeros((128,5,3,2))
 kick(g,H,T,U,X[-1,lo:lo+W],h/2,l,J,packed)
 for k in range(steps-1,-1,-1):
  for i in range(W):edge(g,H,T,U,W+i,i,h,packed)
  # Pure p derivatives at fixed x agree before/after either half kick.
  if k%stride==0 and (k//stride)%2==1:
   idx=(k//stride-1)//2
   for a in range(5):
    r=W+1+a;d=der[idx,a]
    for o in range(2):
     d[0,o]=g[r,o];d[1,o]=H[r,r,o];d[2,o]=U[LUT[r,r,r],o] if packed else T[r,r,r,o]
    out[idx]+=t*l/8*X[k,lo+1+a]*third_obs(X[-1,j],pf[j],d)
  if k>0:kick(g,H,T,U,X[k,lo:lo+W],h,l,J,packed)
 return out[:64]+out[::-1][:64],der
@njit(cache=True)
def direct_coord(X,p,h,l,J,i,j):
 dx=np.zeros((3,W));dp=np.zeros((3,W));dp[0,i]=1.
 for k in range(len(X)-1):
  forward_kick(dx,dp,X[k],h/2,l,J);dx+=h*dp;forward_kick(dx,dp,X[k+1],h/2,l,J)
 d=np.empty((3,2));d[:,0]=dx[:,j];d[:,1]=dp[:,j];return d
@njit(cache=True)
def forward_all(X,pf,h,t,l,J):
 n=X.shape[1];j=n//2;lo=j-C;W0=np.ascontiguousarray(X[:,lo:lo+W]);p=np.ascontiguousarray(pf[lo:lo+W]);stride=(len(X)-1)//256
 d=np.empty((128,5,3,2));out=np.zeros((128,7))
 for k in range(128):
  q=(2*k+1)*stride
  for a in range(5):
   d[k,a]=direct_coord(W0[q:],p,h,l,J,a+1,C);out[k]+=t*l/8*X[q,lo+1+a]*third_obs(X[-1,j],pf[j],d[k,a])
 return out[:64]+out[::-1][:64],d
@njit(cache=True)
def forward_pairs(X,pf,h,t,l,J,P,offset):
 j=X.shape[1]//2;stride=(len(X)-1)//256;out=np.empty((P,7))
 for a in range(P):out[a]=E.paired(X,pf,h,t,l,J,j,j-3,j+4,(2*((offset+a*(64//P))%64)+1)*stride)
 return out
@njit(cache=True)
def batch(x,p,u,t,l,J,P,mode):
 out=np.zeros((len(x),7))
 for a in range(len(x)):
  X,pf,h=E.path(x[a],p[a],t,E.DT,l,J)
  if mode>0:z,_=sweep(X,pf,h,t,l,J,mode==2)
  else:
   k=min(int(128*u[a]),127);z=forward_pairs(X,pf,h,t,l,J,P,min(k,127-k))
  for i in range(len(z)):out[a]+=z[i]/len(z)
 return out
