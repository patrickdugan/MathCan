from gym import *
if __name__=='__main__':
    rows=[]; n=64;j=n//2
    # Stress configuration selected after pilot, independently scrambled; not a sealed confirmatory set.
    for l,J,t in [(.05,.4,4.),(.2,.15,4.),(.1,.3,6.),(.1,.3,8.),(.2,.4,6.),(.2,.4,8.)]:
      for seed in [1401,1402,1403]:
        x,p,u=draw(n,512,seed); b,c,ac,ss=timed(x,p,u,t,.05,l,J,j,np.arange(n));full=b+c.sum(0)
        for rad in range(7):
          mask=abs(np.arange(n)-j)<=rad;lo=j-rad-2;hi=j+rad+3;bb,cc,_,s=timed(x[:,lo:hi].copy(),p[:,lo:hi].copy(),u,t,.05,l,J,j-lo,np.flatnonzero(mask[lo:hi]));rows.append(dict(l=l,J=J,t=t,seed=seed,R=rad,base=b.tolist(),full=full.tolist(),insert=(b+c[mask].sum(0)).tolist(),local=(bb+cc.sum(0)).tolist(),corr=c.sum(0).tolist(),full_s=ss,local_s=s))
      print(l,J,t,flush=True);(R/'stress.json').write_text(json.dumps(rows))
    print('RSS KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
