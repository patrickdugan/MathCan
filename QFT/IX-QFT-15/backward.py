"""Exact dense backward jets of the two terminal coordinates of a Verlet map.

Coordinates are ordered (x_0..x_{n-1},p_0..p_{n-1}). Each shear pulls
back g,H,T. The arrays are full, rather than packed symmetric tensors.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'IX-QFT-06'))
from gym import njit, path, jet
import numpy as np

@njit(cache=True)
def shear(g,H,T,n,offset,src,diag,side):
    # J = I + sparse off-diagonal block. Each target covector coordinate
    # offset+a adds source src+a and optional adjacent source coordinates.
    # For each axis, sources are disjoint from the target coordinates.
    d=2*n
    for a in range(n):
        i=offset+a; r=src+a; c=diag[a]
        left=side if a>0 else 0.; right=side if a+1<n else 0.
        r0=r-1 if a>0 else r; r1=r+1 if a+1<n else r
        g[i]+=c*g[r]+left*g[r0]+right*g[r1]
        for b in range(d):
            H[i,b]+=c*H[r,b]+left*H[r0,b]+right*H[r1,b]
            for k in range(d):
                T[i,b,k]+=c*T[r,b,k]+left*T[r0,b,k]+right*T[r1,b,k]
        # second and third tensor axes must be transformed in separate passes
    for a in range(n):
        i=offset+a; r=src+a; c=diag[a]
        left=side if a>0 else 0.; right=side if a+1<n else 0.
        r0=r-1 if a>0 else r; r1=r+1 if a+1<n else r
        for b in range(d):
            H[b,i]+=c*H[b,r]+left*H[b,r0]+right*H[b,r1]
            for k in range(d):
                T[b,i,k]+=c*T[b,r,k]+left*T[b,r0,k]+right*T[b,r1,k]
    for b in range(d):
        for k in range(d):
            for a in range(n):
                i=offset+a; r=src+a
                left=side if a>0 else 0.; right=side if a+1<n else 0.
                r0=r-1 if a>0 else r; r1=r+1 if a+1<n else r
                T[b,k,i]+=diag[a]*T[b,k,r]+left*T[b,k,r0]+right*T[b,k,r1]

@njit(cache=True)
def drift(g,H,T,n,h):
    d=2*n
    for a in range(n):
        i=n+a
        g[i]+=h*g[a]
        for b in range(d):
            H[i,b]+=h*H[a,b]
            for k in range(d): T[i,b,k]+=h*T[a,b,k]
    for b in range(d):
        for a in range(n):
            i=n+a
            H[b,i]+=h*H[b,a]
            for k in range(d): T[b,i,k]+=h*T[b,a,k]
    for b in range(d):
        for k in range(d):
            for a in range(n): T[b,k,n+a]+=h*T[b,k,a]

@njit(cache=True)
def kick_back(g,H,T,x,h,l,J):
    n=len(x); d=2*n
    shear(g,H,T,n,0,n,h*(-1.-3*l*x*x),-h*J)
    # After linear transport, H[p_a,k] equals (old H J)[p_a,k].
    # Only K[p_a,x_a,x_a] and L[p_a,x_a,x_a,x_a] are nonzero.
    for a in range(n):
        p=n+a; k2=-6*h*l*x[a]; k3=-6*h*l
        H[a,a]+=k2*g[p]
        for b in range(d):
            w=k2*H[p,b]
            T[a,a,b]+=w; T[a,b,a]+=w; T[b,a,a]+=w
        T[a,a,a]+=k3*g[p]

@njit(cache=True)
def sweep(X,h,l,J,j,sites,idx):
    """Return coordinate jets [node,site,coordinate,order] on a full path.

    Adjacent half-kicks are fused. Pure momentum derivatives at a node
    are invariant under its position-only kick. The fused sweep is thus
    equivalent to the full suffix map for the requested pure derivatives.
    """
    n=X.shape[1]; d=2*n; steps=X.shape[0]-1
    out=np.zeros((len(idx),len(sites),2,3))
    for c in range(2):
        g=np.zeros(d); H=np.zeros((d,d)); T=np.zeros((d,d,d)); g[c*n+j]=1.
        r=len(idx)-1
        # terminal pure momentum jets are unchanged by final half-kick
        if r>=0 and idx[r]==steps:
            for a in range(len(sites)):
                p=n+sites[a]; out[r,a,c,0]=g[p]
            r-=1
        kick_back(g,H,T,X[steps],h/2,l,J)
        for k in range(steps-1,-1,-1):
            drift(g,H,T,n,h)
            # At this point we are on the far side of the kick at k.
            # Its p-only derivatives agree on either side.
            if r>=0 and k==idx[r]:
                for a in range(len(sites)):
                    p=n+sites[a]; out[r,a,c,0]=g[p]; out[r,a,c,1]=H[p,p]; out[r,a,c,2]=T[p,p,p]
                r-=1
            if r<0: break
            kick_back(g,H,T,X[k],h,l,J)
    return out

@njit(cache=True)
def combine(X,pf,coord,idx,t,l,j,sites):
    out=np.zeros((len(idx),7)); x=X[-1,j]; v=pf[j]; si=np.sin(x); co=np.cos(x)
    for b in range(len(idx)):
        for a in range(len(sites)):
            q,r,s=coord[b,a,0]; u,w,z=coord[b,a,1]
            fac=t*l/4*X[idx[b],sites[a]]
            out[b]+=fac*np.array([s/2,z/2,(2*x*s+6*q*r)/4,(2*v*z+6*u*w)/4,(3*v*v*z+18*v*u*w+6*u**3)/8,-si*s-3*co*q*r+si*q**3,co*s-3*si*q*r-co*q**3])
    return out

@njit(cache=True)
def backward(x,p,t,dt,l,J,j,sites,idx):
    out=np.zeros((len(x),len(idx),7))
    for a in range(len(x)):
        X,pf,h=path(x[a],p[a],t,dt,l,J)
        coord=sweep(X,h,l,J,j,sites,idx)
        out[a]=combine(X,pf,coord,idx,t,l,j,sites)
    return out

@njit(cache=True)
def forward(x,p,t,dt,l,J,j,sites,idx):
    out=np.zeros((len(x),len(idx),7))
    for a in range(len(x)):
        X,pf,h=path(x[a],p[a],t,dt,l,J)
        for b in range(len(idx)):
            for i in sites: out[a,b]+=t*l/4*X[idx[b],i]*jet(X[idx[b]:],pf,h,l,J,i,j)
    return out

@njit(cache=True)
def sym_shear(g,H,T,i,r,w,nonlinear_src,k2,k3):
    """Pull back through one changed covector coordinate, preserving symmetry.

    Update highest multiplicity of i first so sources are always old entries.
    The underlying state shear is identity plus dependence on coordinate i.
    """
    d=len(g); m=len(r)
    z=T[i,i,i]; h=H[i,i]; a=g[i]
    for b in range(m):
        rb=r[b]; wb=w[b]
        z+=3*wb*T[i,i,rb]; h+=2*wb*H[i,rb]; a+=wb*g[rb]
        for c in range(m):
            rc=r[c]; wc=w[c]
            z+=3*wb*wc*T[i,rb,rc]; h+=wb*wc*H[rb,rc]
            for e in range(m): z+=wb*wc*w[e]*T[rb,rc,r[e]]
    if nonlinear_src>=0:
        cross=H[nonlinear_src,i]
        for b in range(m): cross+=w[b]*H[nonlinear_src,r[b]]
        z+=3*k2*cross+k3*g[nonlinear_src]; h+=k2*g[nonlinear_src]
    T[i,i,i]=z; H[i,i]=h; g[i]=a
    for b in range(d):
        if b==i: continue
        v=T[i,i,b]; h=H[i,b]
        for c in range(m):
            rc=r[c]; wc=w[c]; v+=2*wc*T[i,rc,b]; h+=wc*H[rc,b]
            for e in range(m): v+=wc*w[e]*T[rc,r[e],b]
        if nonlinear_src>=0: v+=k2*H[nonlinear_src,b]
        T[i,i,b]=v; T[i,b,i]=v; T[b,i,i]=v
        H[i,b]=h; H[b,i]=h
    for b in range(d):
        if b==i: continue
        for c in range(b,d):
            if c==i: continue
            v=T[i,b,c]
            for e in range(m): v+=w[e]*T[r[e],b,c]
            T[i,b,c]=v; T[i,c,b]=v; T[b,i,c]=v; T[c,i,b]=v; T[b,c,i]=v; T[c,b,i]=v

@njit(cache=True)
def sym_drift(g,H,T,n,h):
    r=np.empty(1,np.int64); w=np.empty(1); w[0]=h
    for a in range(n):
        r[0]=a; sym_shear(g,H,T,n+a,r,w,-1,0.,0.)

@njit(cache=True)
def sym_kick(g,H,T,x,h,l,J):
    n=len(x); r=np.empty(3,np.int64); w=np.empty(3)
    for a in range(n):
        r[0]=n+a; w[0]=h*(-1.-3*l*x[a]*x[a]); m=1
        if a>0: r[m]=n+a-1; w[m]=-h*J; m+=1
        if a+1<n: r[m]=n+a+1; w[m]=-h*J; m+=1
        sym_shear(g,H,T,a,r[:m],w[:m],n+a,-6*h*l*x[a],-6*h*l)

@njit(cache=True)
def sym_sweep(X,h,l,J,j,sites,idx):
    n=X.shape[1]; d=2*n; steps=X.shape[0]-1
    out=np.zeros((len(idx),len(sites),2,3))
    for c in range(2):
        g=np.zeros(d); H=np.zeros((d,d)); T=np.zeros((d,d,d)); g[c*n+j]=1.
        r=len(idx)-1
        if r>=0 and idx[r]==steps:
            for a in range(len(sites)):
                p=n+sites[a]; out[r,a,c,0]=g[p]
            r-=1
        sym_kick(g,H,T,X[steps],h/2,l,J)
        for k in range(steps-1,-1,-1):
            sym_drift(g,H,T,n,h)
            if r>=0 and k==idx[r]:
                for a in range(len(sites)):
                    p=n+sites[a]; out[r,a,c,0]=g[p]; out[r,a,c,1]=H[p,p]; out[r,a,c,2]=T[p,p,p]
                r-=1
            if r<0: break
            sym_kick(g,H,T,X[k],h,l,J)
    return out

@njit(cache=True)
def symmetric(x,p,t,dt,l,J,j,sites,idx):
    out=np.zeros((len(x),len(idx),7))
    for a in range(len(x)):
        X,pf,h=path(x[a],p[a],t,dt,l,J)
        coord=sym_sweep(X,h,l,J,j,sites,idx)
        out[a]=combine(X,pf,coord,idx,t,l,j,sites)
    return out
