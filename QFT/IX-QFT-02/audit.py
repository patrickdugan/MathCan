"""Independent refinement and cost accounting for IX-QFT-02."""
from gym import *
from reference import quantum_obs
from collections import Counter

def lean_wave(lam,n=512,dt=.0025):
    tic=time.perf_counter();dx=18/n;x=-9+dx*np.arange(n);p=2*np.pi*np.fft.fftfreq(n,dx)
    psi=np.exp(-.5*(x-1.5)**2+.5j*x);psi/=np.linalg.norm(psi)
    ev=np.exp(-.5j*dt*(x*x/2+lam*x**4/4));ek=np.exp(-.5j*dt*p*p);out={};start=0
    for t in TS:
        for _ in range(start,round(t/dt)):psi=ev*ifft(ek*fft(ev*psi,norm='ortho'),norm='ortho')
        start=round(t/dt);v=quantum_obs(psi,[x],[p],1);out[t]=(np.array([v[k] for k in NAMES]),time.perf_counter()-tic)
    return out

def main():
    tic=time.perf_counter();r=json.loads((OUT/'results.json').read_text());obs=list(csv.DictReader((OUT/'observables.csv').open()));lookup={}
    for a in obs:
        key=(float(a['lambda']),float(a['time']),a['observable']);lookup.setdefault(key,{})[int(a['depth'])]=a
    def v(a):return complex(float(a['approx_re']),float(a['approx_im']))
    def choose(a,tol,m):
        for j in (0,1):
            if m*(float(a[j]['refinement'])+abs(v(a[j+1])-v(a[j]))+float(a[j+1]['refinement']))<=tol:return j
        return 'fallback'
    # Preexisting development split and the same multiplier selection as panel controller.
    decisions=[]
    for tol in TOLS:
        mult=next((m for m in (1,2,4,8) if all((j:=choose(a,tol,m))=='fallback' or float(a[j]['error'])<=tol for (lam,t,k),a in lookup.items() if lam in DEV)),16)
        for (lam,t,k),a in lookup.items():
            j=choose(a,tol,mult);e=None if j=='fallback' else float(a[j]['error']);decisions.append({'lambda':lam,'time':t,'observable':k,'split':'dev' if lam in DEV else 'holdout','tol':tol,'multiplier':mult,'choice':j,'error':e,'false_accept':e is not None and e>tol})
    with (OUT/'observable_controller.csv').open('w') as f:w=csv.DictWriter(f,fieldnames=list(decisions[0]));w.writeheader();w.writerows(decisions)
    # Compare third derivative with centered finite difference (independent numerical check).
    x0=np.array([.7,1.5,-.5]);p0=np.array([.3,-.8,1.]);v0=advance(.35,x0,p0,.005,200,True);fd=[]
    for h in (.004,.002,.001):
        a,b,c,d=[advance(.35,x0,p0+q*h,.005,200) for q in (2,1,-1,-2)]
        est=[(a[i]-2*b[i]+2*c[i]-d[i])/(2*h**3) for i in (0,1)]
        fd.append({'h':h,'error':max(err(est[0],v0[6]),err(est[1],v0[7]))})
    refinements=[];timing=[]
    for lam in DEV+TEST:
        q=lean_wave(lam);timing.append({'lambda':lam,'wave_panel_s':q[4.][1]})
        if lam not in (.1,.2,.8):continue
        # Finer exact Wigner control; second grid doubles near-cutoff resolution.
        f=spectral(lam,256,.01,0,True);a=spectral(lam,256,.01,2)
        for t in (4.,):
            base,corr,bs,tot=trajectory(lam,t,14,round(t/.01),8301);base2,corr2,bs2,tot2=trajectory(lam,t,14,round(t/.01),8302)
            Q=q[t][0];B=a[t]['terms'];c=(corr+corr2)/2;b=(base+base2)/2
            refinements.append({'lambda':lam,'time':t,'fine_full_wigner_error':err(f[t]['terms'][0],Q),'fine_grid_errors':[err(x,Q) for x in np.cumsum(B,axis=0)],'fine_grid_l1':list(a[t]['l1']),'fine_grid_edge_l1':list(a[t]['edge_l1']),'jet_base_error':err(b,Q),'jet_corrected_error':err(b+c,Q),'jet_scramble_difference':err(corr,corr2),'jet_grid_correction_difference':err(c,B[1]),'jet_total_s':tot+tot2,'jet_samples_per_scramble':16384})
        print(lam,refinements[-1],flush=True)
    groups=[]
    for s in ('dev','holdout'):
        for tol in TOLS:
            a=[x for x in decisions if x['split']==s and x['tol']==tol];groups.append({'split':s,'tol':tol,'counts':dict(Counter(str(x['choice']) for x in a)),'false_accepts':sum(x['false_accept'] for x in a),'multiplier':a[0]['multiplier']})
    # One run per lambda supplies all checkpoints: charge both complete hierarchy runs, plus full wave panel for every fallback-containing lambda.
    cost=[]
    for s in ('dev','holdout'):
        for tol in TOLS:
            a=[x for x in r['controller'] if x['split']==s and x['tol']==tol];lams=sorted({x['lambda'] for x in a});lookup_t={x['lambda']:x['wave_panel_s'] for x in timing};fallback={x['lambda'] for x in a if x['choice']=='fallback'}
            monitor=sum(x['hierarchy_coarse_s']+x['hierarchy_fine_s'] for x in r['costs'] if x['lambda'] in lams);base=sum(lookup_t[x] for x in lams);fb=sum(lookup_t[x] for x in fallback)
            cost.append({'split':s,'tol':tol,'monitor_s':monitor,'fallback_s':fb,'wave_only_s':base,'charged_ratio':(monitor+fb)/base})
    result={'finite_difference_jet':fd,'refinements':refinements,'observable_controller_summary':groups,'lean_wave_timing':timing,'controller_cost_replay':cost,'elapsed_s':time.perf_counter()-tic,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    (OUT/'audit.json').write_text(json.dumps(result,indent=2)+'\n');print('groups',groups,'cost',cost,'finite difference',fd,'elapsed',result['elapsed_s'],flush=True)
if __name__=='__main__':main()
