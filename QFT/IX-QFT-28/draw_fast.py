"""Post-hoc independent LMS+shift sampler using only needed direction columns.
Same randomization law as SciPy 30-bit LMS+shift; different seed-to-scramble map.
Private SciPy attributes used only to obtain direction numbers and verify algebra.
"""
import time,json
import numpy as np
from scipy.stats import qmc
from scipy.stats._qmc import _cscramble
import run as R
BITS=30;B=2**BITS;POW=np.left_shift(np.uint32(1),np.arange(BITS-1,-1,-1,dtype=np.uint32)) 
# Independent strict-lower entries; row order MSB to LSB.
STRICT=np.concatenate((np.zeros(1,dtype=np.uint32),np.cumsum(POW[:-1],dtype=np.uint32)))

def cached(d):return qmc.Sobol(d,scramble=False,bits=BITS)._sv.copy()
def parameters(d,s):
 rng=np.random.default_rng(s);shift=rng.integers(0,B,size=d,dtype=np.uint32);rows=(rng.integers(0,B,size=(d,BITS),dtype=np.uint32)&STRICT)|POW
 return shift,rows
def multiply(rows,columns):
 p=np.bitwise_count(rows[:,:,None]&columns[:,None,:])&1
 return np.sum(p*POW[None,:,None],axis=1,dtype=np.uint32)
def fast(sv,m,s):
 d=sv.shape[0];k=m.bit_length()-1;assert m==1<<k and 0<k<=BITS;shift,rows=parameters(d,s);cols=multiply(rows,sv[:,:k]);z=np.empty((m,d),np.uint32);z[0]=shift
 for i in range(1,m):z[i]=z[i-1]^cols[:,(i&-i).bit_length()-1]
 return z

def check(sv,m,s):
 d=sv.shape[0];shift,rows=parameters(d,s);ltm=((rows[:,:,None]&POW)!=0).astype(np.uint32);full=sv.copy();_cscramble(dim=d,bits=BITS,ltm=ltm,sv=full);assert np.array_equal(multiply(rows,sv),full)
 base=(qmc.Sobol(d,scramble=False,bits=BITS).random_base2(m.bit_length()-1)*B).astype(np.uint32);got=fast(sv,m,s);expect=np.empty_like(got)
 for j,u in enumerate(base):expect[j]=multiply(rows,u[:,None])[:,0]^shift
 assert np.array_equal(got,expect);return d*BITS+got.size

def main():
 out=[];checks=0
 for n in (257,513):
  d=2*n+2;st=time.perf_counter();sv=cached(d);setup=time.perf_counter()-st
  for m in (32,64,128):
   checks+=check(sv,m,R.seed(n%100,9,m));rows=[]
   for j in range(8):
    s=R.seed(n%100,9,m*100+j);ts={}
    for a in (('scipy','fast') if j%2==0 else ('fast','scipy')):
     st=time.perf_counter();z=(qmc.Sobol(d,scramble=True,bits=BITS,seed=s).random_base2(m.bit_length()-1)*B).astype(np.uint32) if a=='scipy' else fast(sv,m,s);ts[a]=time.perf_counter()-st;assert z.shape==(m,d) and np.all(z<B)
    rows.append(ts)
   out.append(dict(n=n,m=m,setup=setup,cache_bytes=sv.nbytes,rows=rows,speed=float(np.median([r['scipy'] for r in rows])/np.median([r['fast'] for r in rows]))))
 rec=dict(parent=R.PARENT,checks=checks,rows=out);(R.ROOT/'receipts/draw_fast.json').write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec,separators=(',',':')))
if __name__=='__main__':main()
