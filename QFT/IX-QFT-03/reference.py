from gym import *
import scipy.sparse as sp
from scipy.sparse.linalg import expm_multiply
from scipy.linalg import expm
from scipy.special import gammaln

def quantum(n,d,l,J):
    start=time.perf_counter(); k=d+16; a=np.diag(np.sqrt(np.arange(1,k)),1); x=(a+a.T)/np.sqrt(2); p=1j*(a.T-a)/np.sqrt(2)
    cut=lambda a: a[:d,:d]; x2=x@x; p2=p@p; x4=x2@x2
    h=sp.csr_matrix(np.diag(np.arange(d)+.5)+l/4*cut(x4)); xx=sp.csr_matrix(cut(x)); ident=sp.eye(d,format='csr')
    def kron(ops):
        z=ops[0]
        for o in ops[1:]:z=sp.kron(z,o,format='csr')
        return z
    H=sp.csr_matrix((d**n,d**n))
    for i in range(n):
        ops=[ident]*n;ops[i]=h;H+=kron(ops)
        if i<n-1:
            ops=[ident]*n;ops[i]=xx;ops[i+1]=xx;H+=J*kron(ops)
    H.eliminate_zeros(); build=time.perf_counter()-start
    j=n//2; off=np.arange(n)-j; al=(.2+1.3*np.exp(-off**2/2)+1j*(.1+.4*np.exp(-off**2/2)))/np.sqrt(2)
    psi=np.array([1.+0j]); inds=np.arange(d)
    for alpha in al:
        v=np.exp(-abs(alpha)**2/2)*alpha**inds*np.exp(-.5*gammaln(inds+1));psi=np.kron(psi,v/np.linalg.norm(v))
    ex=expm(1j*x); O=[cut(x)/2,cut(p)/2,cut(x2)/4,cut(p2)/4,cut(p2@p)/8,cut(ex.real),cut(ex.imag)]
    results=[]; last=0.
    for t in [2.,4.]:
        st=time.perf_counter();psi=expm_multiply((-1j*(t-last))*H,psi,traceA=-1j*(t-last)*H.diagonal().sum());prop=time.perf_counter()-st;last=t
        mat=np.moveaxis(psi.reshape([d]*n),j,0).reshape(d,-1);rho=mat@mat.conj().T
        vals=[float(np.trace(o@rho).real) for o in O]; high=[]
        for i in range(n):
            m=np.moveaxis(psi.reshape([d]*n),i,0);high.append(float(np.sum(abs(m[-2:])**2)))
        results.append(dict(n=n,d=d,l=l,J=J,t=t,values=vals,norm=float(np.linalg.norm(psi)),top2=max(high),build_s=build,prop_s=prop,dim=d**n,nnz=H.nnz))
    return results
if __name__=='__main__':
    n=int(sys.argv[1]); rows=[]
    for l,J in [(.05,.15),(.2,.4),(0.,.4)]:
        for d in ([16,24,32] if n==2 else [10,14]):
            q=quantum(n,d,l,J);rows+=q; (R/f'quantum_{n}.json').write_text(json.dumps(rows)); print(n,d,l,J,[(r['t'],round(r['prop_s'],3),r['top2']) for r in q],flush=True)
    print('RSS KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
