from hartree import *
from control import harmonic
from scipy.special import roots_legendre

def main():
    audits=[]; st=time.perf_counter()
    for n,l,J,t in [(9,0.,.4,4.),(9,.025,.15,2.),(9,.05,.15,4.),(9,.2,.4,4.),(13,.2,.4,8.)]:
        j=n//2; sites=np.arange(j-2,j+3); g=Gaussian(n,l,J,j,t);gf=Gaussian(n,l,J,j,t,tol=1e-12); er=g.expectation(sites);erf=gf.expectation(sites,128)
        # check inverse transition using generic dense inversion, and independent Wick quadrature of force residual.
        s=np.linspace(0,t,17); mu,S,a,b,cov=g.coefficients(s,sites); ref=np.stack([g.S@np.linalg.inv(z) for z in S]);inv_gap=max(np.max(abs(a-ref[:,j,n+sites])),np.max(abs(b-ref[:,n+j,n+sites])))
        v=.5*np.sum(S[:,:n,:]**2,axis=2);m=mu[:,:n]; rem=6*v**3+18*m*m*v*v; harm=m**6+15*m**4*v+45*m*m*v*v+15*v**3
        # Gauss-Hermite integrates degree six exactly; check orthogonality and squared residual.
        nodes,weights=np.polynomial.hermite.hermgauss(8); z=np.sqrt(2*v[...,None])*nodes; residual=z**3+3*m[...,None]*z*z-3*v[...,None]*z-3*m[...,None]*v[...,None];w=weights/np.sqrt(np.pi)
        wick_gap=float(max(np.max(abs(residual@w)),np.max(abs((z*residual)@w)),np.max(abs((residual**2)@w-rem))))
        harmonic_gap=None
        if l==0:
            h,_=harmonic(n,J,j,sites,t);x,p,u=draw(n,128,992); hb,hr,he,her=h(x,p,u,.2);g.l=.2; gb,gr=g.evaluate(x,p,u,sites);harmonic_gap=float(max(np.max(abs(hb-gb)),np.max(abs(hr-gr)),np.max(abs(he-g.eo)),np.max(abs(her-g.expectation(sites)))))
        # 4 independently scrambled paired timestep refinements; no claims of rigorous bound.
        diffs=[]; costs=[]
        for seed in range(5400,5404):
            x,p,u=draw(n,512,seed); zs=[]
            for dt in [.025,.0125]:
                ss=time.perf_counter();b0,c0=run(x,p,u,t,dt,l,J,j,sites);zs.append((b0+c0.sum(1)).mean(0));costs.append(time.perf_counter()-ss)
            diffs.append((zs[0]-zs[1]).tolist())
        audit=dict(n=n,l=l,J=J,t=t,ref_expectation_refinement=float(max(np.max(abs(g.eo-gf.eo)),np.max(abs(er-erf)))),transition_inverse_gap=float(inv_gap),wick_gap=wick_gap,harmonic_gap=harmonic_gap,force_residual_rms_ratio=float(np.sqrt(rem.sum()/harm.sum())),max_site_time_rms_ratio=float(np.max(np.sqrt(rem/harm))),dt_diffs=diffs,dt_max=float(np.max(abs(np.array(diffs)))),seconds=sum(costs));audits.append(audit)
        print(audit,flush=True);(R/'audit.json').write_text(json.dumps(dict(audits=audits,elapsed_s=time.perf_counter()-st),indent=2))
if __name__=='__main__':main()
